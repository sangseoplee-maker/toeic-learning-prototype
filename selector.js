/*!
 * TOEIC adaptive selection & scoring engine (prototype)
 * Aligned with the finalized 31-page app spec (2026-12-22):
 *   - 3-parameter IRT (fixed guessing: 0.25 for 4-choice, 0.33 for Part 2 3-choice)
 *   - separate LC / RC theta via EAP, time weight half-life 30 days (recent 90 days)
 *   - score conversion: raw 5~495 per section, 5-point steps, 90% confidence range
 *   - subType mastery M_k = weighted mean(y_j - P_j(theta)), half-life 21 days
 *   - weakness Gain_k = -M_k * n_k * g  (expected score gain if fixed)
 *   - daily mini test 10 = review 2 + weakness 4 + challenge 3 + anchor 1 (LC 5 / RC 5)
 *   - spaced repetition 1 / 3 / 7 / 14 / 30 days, priority 착각 > 고질 > 일반 > 불안
 *   - battle Elo (K=32 for the first 30 games, then K=16), separate from TOEIC estimate
 *
 * Works in Node (module.exports) and the browser (window.ToeicSelector). No dependencies.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.ToeicSelector = factory();
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  var DAY = 24 * 60 * 60 * 1000;

  var REVIEW_INTERVALS = [1, 3, 7, 14, 30];      // days
  var THETA_HALFLIFE_DAYS = 30;
  var MASTERY_HALFLIFE_DAYS = 21;
  var RESPONSE_WINDOW_DAYS = 90;

  var MIN_VALID_N = 8;        // < 8: 아직 판단하기 일러요 / 8~19: 잠정 / >= 20: 확정
  var WEAK_THRESHOLD = -0.10;
  var STRONG_THRESHOLD = 0.10;
  var Z_80 = 1.2816;          // 80% CI for weak/strong judgment
  var Z_90 = 1.645;           // 90% CI for score range

  var GUESSING_4 = 0.25;
  var GUESSING_3 = 0.33;

  // Temporary pre-beta conversion (theta -> raw 5~495). Replaced once real
  // score data exists (spec p.16 / p.18: A, B from beta testers with real TOEIC scores).
  var CONVERSION = { A: 250, B: 80 };

  var G_PER_ITEM = 5; // approx. TOEIC points per item (spec p.16)

  // Official L&R 200-question blueprint (spec p.1-2)
  var BLUEPRINT = { 1: 6, 2: 25, 3: 39, 4: 30, 5: 30, 6: 16, 7: 54 };

  var DEFAULT_WRONG_RATE = { 1: 0.15, 2: 0.28, 3: 0.40, 4: 0.52, 5: 0.65 };
  var SET_PARTS = { 3: true, 4: true, 6: true, 7: true };

  var REVIEW_PRIORITY = { '착각': 0, '고질': 1, '일반': 2, '불안': 3 };

  var THETA_GRID = (function () {
    var grid = [];
    for (var t = -4; t <= 4.0001; t += 0.05) grid.push(Math.round(t * 1000) / 1000);
    return grid;
  })();

  // ---------------------------------------------------------------- utils
  function clamp(v, lo, hi) { return Math.max(lo, Math.min(hi, v)); }
  function round(v, d) { var p = Math.pow(10, d == null ? 2 : d); return Math.round(v * p) / p; }
  function nowOf(options) {
    if (options && typeof options === 'object' && typeof options.now === 'number') return options.now;
    if (typeof options === 'number') return options;
    return Date.now();
  }
  function shuffle(arr, rng) {
    var a = arr.slice();
    for (var i = a.length - 1; i > 0; i--) {
      var j = Math.floor(rng() * (i + 1));
      var tmp = a[i]; a[i] = a[j]; a[j] = tmp;
    }
    return a;
  }
  function normalizeBank(bank) {
    if (Array.isArray(bank)) return bank;
    if (bank && Array.isArray(bank.items)) return bank.items;
    return [];
  }
  function sectionOfPart(part) { return Number(part) <= 4 ? 'LC' : 'RC'; }
  function partOf(item) { return Number(item && item.part) || 0; }
  function subTypeOf(item) { return (item && item.subType) || ('part.' + partOf(item)); }

  function guessingOf(item) { return partOf(item) === 2 ? GUESSING_3 : GUESSING_4; }
  function discriminationOf(item) {
    if (typeof item.a === 'number' && item.a > 0) return item.a;
    if (item.stats && typeof item.stats.discrimination === 'number' && item.stats.discrimination > 0) return item.stats.discrimination;
    return 1.0;
  }
  function predictedWrongRate(item) {
    if (typeof item.predictedWrongRate === 'number') return clamp(item.predictedWrongRate, 0.01, 0.95);
    var d = clamp(Math.round(Number(item.difficulty) || 3), 1, 5);
    return DEFAULT_WRONG_RATE[d];
  }
  function predictedCorrectAtZero(item) {
    if (typeof item.predictedCorrectRate === 'number') return clamp(item.predictedCorrectRate, 0.01, 0.99);
    return clamp(1 - predictedWrongRate(item), 0.01, 0.99);
  }
  // b_i^(0) = -ln( (p_i - c_i) / (1 - p_i) ) / a_i   (a_i starts at 1.0)
  function itemB(item) {
    if (typeof item.b === 'number' && isFinite(item.b)) return item.b;
    if (typeof item.stats === 'number') return item.stats;
    var c = guessingOf(item);
    var a = discriminationOf(item);
    var p = predictedCorrectAtZero(item);
    if (p <= c + 0.02) p = c + 0.02;
    if (p >= 0.995) p = 0.995;
    return -Math.log((p - c) / (1 - p)) / a;
  }
  function itemC(item) {
    if (typeof item.c === 'number') return item.c;
    return guessingOf(item);
  }
  function prob3pl(theta, a, b, c) {
    return c + (1 - c) / (1 + Math.exp(-a * (theta - b)));
  }
  function itemParams(item) {
    return {
      a: discriminationOf(item),
      b: itemB(item),
      c: guessingOf(item),
      difficulty: clamp(Math.round(Number(item.difficulty) || 3), 1, 5),
      calibrated: isCalibrated(item)
    };
  }
  function probOfItem(item, theta) {
    return prob3pl(theta, discriminationOf(item), itemB(item), guessingOf(item));
  }
  function probFromResponse(r, theta) {
    return prob3pl(theta, r.a, r.b, r.c);
  }
  // Fisher information at theta (for 3PL)
  function fisherInfo(item, theta) {
    var a = discriminationOf(item), c = guessingOf(item);
    var P = probOfItem(item, theta);
    if (P <= c + 1e-9 || P >= 1 - 1e-9) return 0;
    var Q = (P - c) / (1 - c);
    var dP = a * (1 - c) * Q * (1 - Q);
    return (dP * dP) / (P * (1 - P));
  }
  function isCalibrated(item) {
    var s = item && item.stats;
    return !!(s && (s.calibration === 'confirmed' || s.calibration === 'provisional' || s.calibrated === true));
  }
  function isAnchorItem(item) {
    if (!item) return false;
    if (item.isAnchor === true) return true;
    var s = item.stats || {};
    return s.calibration === 'confirmed' || (Number(s.attempts) >= 100);
  }

  // ---------------------------------------------------------------- profile
  function createProfile(options) {
    var o = options || {};
    var mu = typeof o.priorMean === 'number' ? o.priorMean : 0;
    var sd = typeof o.priorSd === 'number' ? o.priorSd : 1;
    return {
      version: 2,
      createdAt: typeof o.now === 'number' ? o.now : null,
      priorMean: mu,
      priorSd: sd,
      theta: { LC: mu, RC: mu },
      se: { LC: sd, RC: sd },
      effN: { LC: 0, RC: 0 },
      responses: [],
      mastery: {},
      reviewQueue: [],
      history: {},
      trapHistory: [],
      streak: { correct: 0, wrong: 0 },
      stats: { totalSolved: 0, totalCorrect: 0, totalTimeSec: 0, sessions: 0 }
    };
  }

  function ensureProfile(profile) {
    var p = profile && typeof profile === 'object' ? JSON.parse(JSON.stringify(profile)) : createProfile();
    var base = createProfile();
    var keys = Object.keys(base);
    for (var i = 0; i < keys.length; i++) {
      var k = keys[i];
      if (p[k] === undefined || p[k] === null) p[k] = base[k];
    }
    if (!p.theta || typeof p.theta !== 'object') p.theta = { LC: p.priorMean || 0, RC: p.priorMean || 0 };
    if (!p.se || typeof p.se !== 'object') p.se = { LC: 1, RC: 1 };
    if (!p.effN || typeof p.effN !== 'object') p.effN = { LC: 0, RC: 0 };
    if (!Array.isArray(p.responses)) p.responses = [];
    if (!Array.isArray(p.reviewQueue)) p.reviewQueue = [];
    if (!Array.isArray(p.trapHistory)) p.trapHistory = [];
    if (!p.history || typeof p.history !== 'object') p.history = {};
    if (!p.mastery || typeof p.mastery !== 'object') p.mastery = {};
    if (!p.streak) p.streak = { correct: 0, wrong: 0 };
    if (!p.stats) p.stats = { totalSolved: 0, totalCorrect: 0, totalTimeSec: 0, sessions: 0 };
    return p;
  }

  // ---------------------------------------------------------------- EAP theta
  function eapEstimate(responses, section, priorMean, priorSd) {
    var grid = THETA_GRID;
    var n = grid.length;
    var logW = new Array(n);
    var maxLog = -Infinity;
    var rel = responses.filter(function (r) { return r && r.section === section; });
    for (var i = 0; i < n; i++) {
      var th = grid[i];
      var logPrior = -0.5 * Math.pow((th - priorMean) / priorSd, 2);
      var logL = 0;
      for (var j = 0; j < rel.length; j++) {
        var r = rel[j];
        var P = probFromResponse(r, th);
        P = clamp(P, 1e-9, 1 - 1e-9);
        logL += r.w * (r.correct ? Math.log(P) : Math.log(1 - P));
      }
      logW[i] = logL + logPrior;
      if (logW[i] > maxLog) maxLog = logW[i];
    }
    var den = 0, num = 0;
    for (var k = 0; k < n; k++) {
      var w = Math.exp(logW[k] - maxLog);
      logW[k] = w;
      den += w;
      num += w * grid[k];
    }
    var mean = den > 0 ? num / den : priorMean;
    var varNum = 0;
    for (var m = 0; m < n; m++) varNum += logW[m] * Math.pow(grid[m] - mean, 2);
    var variance = den > 0 ? varNum / den : priorSd * priorSd;
    return { theta: mean, se: Math.sqrt(Math.max(variance, 1e-6)) };
  }

  // Recompute theta/SE per section and mastery per subType from profile.responses.
  function recompute(profile, now) {
    var p = profile;
    var t = typeof now === 'number' ? now : Date.now();
    var windowMs = RESPONSE_WINDOW_DAYS * DAY;

    // 1) attach time weights to responses (kept for mastery), and section
    var recent = [];
    for (var i = 0; i < p.responses.length; i++) {
      var r = p.responses[i];
      if (!r || typeof r.at !== 'number') continue;
      var age = t - r.at;
      if (age > windowMs) continue;
      var r2 = Object.assign({}, r);
      r2.section = r.section || sectionOfPart(r.part);
      r2.days = age / DAY;
      r2.wTime = Math.pow(0.5, r2.days / THETA_HALFLIFE_DAYS);
      var uncal = r2.calibrated === false;
      r2.w = r2.wTime;
      if (r2.groupId) r2.w *= 0.8;          // set-internal item weight 0.8 initially
      if (uncal) r2.w *= 0.7;               // uncalibrated difficulty weight 0.7
      recent.push(r2);
    }

    ['LC', 'RC'].forEach(function (sec) {
      var rel = recent.filter(function (r) { return r.section === sec; });
      var est = eapEstimate(rel, sec, p.priorMean || 0, p.priorSd || 1);
      var effN = rel.reduce(function (s, r) { return s + r.w; }, 0);
      var uncalW = rel.reduce(function (s, r) { return s + (r.calibrated === false ? r.w : 0); }, 0);
      var se = est.se;
      if (effN > 0 && uncalW / effN > 0.5) se = se * 1.2; // AI predicted only -> SE × 1.2
      p.theta[sec] = round(est.theta, 4);
      p.se[sec] = round(se, 4);
      p.effN[sec] = round(effN, 3);
    });

    // 2) mastery per subType: weighted mean of (y_j - P_j(theta_section)), half-life 21 days
    var groups = {};
    for (var g = 0; g < recent.length; g++) {
      var resp = recent[g];
      var key = resp.subType || ('part.' + resp.part);
      (groups[key] = groups[key] || []).push(resp);
    }
    var mastery = {};
    Object.keys(groups).forEach(function (key) {
      var rows = groups[key];
      var theta = p.theta[rows[0].section];
      var sumW = 0, sumWP = 0, sumWY = 0, sumW2PQ = 0, correct = 0;
      var lastAt = 0;
      for (var j = 0; j < rows.length; j++) {
        var r = rows[j];
        var w = Math.pow(0.5, r.days / MASTERY_HALFLIFE_DAYS);
        if (r.groupId) w *= 0.8;
        if (r.calibrated === false) w *= 0.7;
        var P = clamp(probFromResponse(r, theta), 1e-6, 1 - 1e-6);
        sumW += w;
        sumWP += w * P;
        sumWY += w * (r.correct ? 1 : 0);
        sumW2PQ += w * w * P * (1 - P);
        if (r.correct) correct += 1;
        if (r.at > lastAt) lastAt = r.at;
      }
      var nEff = sumW;
      var M = nEff > 0 ? (sumWY - sumWP) / nEff : 0;
      var seM = nEff > 0 ? Math.sqrt(sumW2PQ) / nEff : 0;
      var expectedAcc = nEff > 0 ? sumWP / nEff : 0.5;
      var attempts = rows.length;
      // display accuracy shrunk toward expected accuracy with 5 pseudo observations
      var displayAccuracy = (correct + 5 * expectedAcc) / (attempts + 5);
      var verdict = 'unknown';
      if (nEff >= MIN_VALID_N) {
        if (M <= WEAK_THRESHOLD && (M + Z_80 * seM) < 0) verdict = 'weak';
        else if (M >= STRONG_THRESHOLD && (M - Z_80 * seM) > 0) verdict = 'strong';
        else verdict = 'normal';
      }
      mastery[key] = {
        subType: key,
        M: round(M, 4),
        se: round(seM, 4),
        nEff: round(nEff, 3),
        attempts: attempts,
        correct: correct,
        expectedAcc: round(expectedAcc, 4),
        displayAccuracy: round(displayAccuracy, 4),
        verdict: verdict,
        label: nEff < MIN_VALID_N ? '아직 판단하기 일러요' : (nEff < 20 ? '잠정' : '확정'),
        lastAt: lastAt
      };
    });
    p.mastery = mastery;

    // 3) trap history window (keep 180 days)
    p.trapHistory = (p.trapHistory || []).filter(function (e) { return e && (t - e.at) <= 180 * DAY; });
    return p;
  }

  // ---------------------------------------------------------------- updateProfile
  function updateProfile(profile, item, isCorrect, timeSec, options) {
    var opts = options && typeof options === 'object' ? options : {};
    var now = nowOf(opts);
    var p = ensureProfile(profile);
    var correct = !!isCorrect;
    var sec = sectionOfPart(item.part);
    var subType = subTypeOf(item);
    var time = Number(timeSec);
    if (!isFinite(time) || time < 0) time = 0;
    var flagged = !!opts.flagged;
    var chosenKey = opts.chosenKey || null;

    var params = itemParams(item);
    var response = {
      itemId: item.id,
      part: partOf(item),
      subType: subType,
      groupId: item.groupId || null,
      correct: correct,
      timeSec: time,
      at: now,
      flagged: flagged,
      chosenKey: chosenKey,
      a: params.a,
      b: params.b,
      c: params.c,
      difficulty: params.difficulty,
      calibrated: params.calibrated
    };
    p.responses.push(response);
    // keep the raw log under a sane cap (localStorage is small); recompute uses 90-day window
    if (p.responses.length > 4000) p.responses = p.responses.slice(p.responses.length - 4000);

    // history
    var h = p.history[item.id] || { timesSeen: 0, correctCount: 0, lastCorrect: null, lastAt: null, lastTimeSec: null };
    h.timesSeen += 1;
    if (correct) h.correctCount += 1;
    h.lastCorrect = correct;
    h.lastAt = now;
    h.lastTimeSec = time;
    h.lastFlagged = flagged;
    p.history[item.id] = h;

    // streak (used by nextDifficulty)
    if (correct) { p.streak.correct += 1; p.streak.wrong = 0; }
    else { p.streak.wrong += 1; p.streak.correct = 0; }

    // trap history
    if (!correct && chosenKey) {
      var ch = (item.choices || []).filter(function (x) { return x.key === chosenKey; })[0];
      if (ch && ch.trapType) {
        p.trapHistory.push({ at: now, subType: subType, trapType: ch.trapType, itemId: item.id });
      }
    }

    // review queue (spaced repetition 1·3·7·14·30, priority 착각 > 고질 > 일반 > 불안)
    var q = p.reviewQueue;
    var qi = -1;
    for (var i = 0; i < q.length; i++) if (q[i].itemId === item.id) { qi = i; break; }
    var rec = qi >= 0 ? q[qi] : null;

    if (!correct) {
      var chronic = !!(rec && (rec.lastResult === 'correct' || rec.stage > 0 || rec.chronic));
      var priority;
      if (chronic) priority = '고질';
      else if (flagged) priority = '일반';
      else priority = '착각';
      if (rec && rec.chronic) { chronic = true; priority = '고질'; }
      var entry = {
        itemId: item.id,
        part: partOf(item),
        subType: subType,
        dueAt: now + REVIEW_INTERVALS[0] * DAY,
        stage: 0,
        intervalDays: REVIEW_INTERVALS[0],
        priority: priority,
        chronic: chronic,
        flagged: flagged,
        addedAt: rec ? rec.addedAt : now,
        lastAt: now,
        lastResult: 'wrong'
      };
      if (qi >= 0) q[qi] = entry; else q.push(entry);
    } else if (rec) {
      if (rec.stage >= REVIEW_INTERVALS.length - 1) {
        q.splice(qi, 1); // graduated
      } else {
        rec.stage += 1;
        rec.intervalDays = REVIEW_INTERVALS[rec.stage];
        rec.dueAt = now + rec.intervalDays * DAY;
        rec.lastAt = now;
        rec.lastResult = 'correct';
        rec.chronic = rec.chronic || false;
      }
    } else if (flagged) {
      // flagged but answered correctly: "불안한 지식" review target
      q.push({
        itemId: item.id,
        part: partOf(item),
        subType: subType,
        dueAt: now + 3 * DAY,
        stage: 0,
        intervalDays: 3,
        priority: '불안',
        chronic: false,
        flagged: true,
        addedAt: now,
        lastAt: now,
        lastResult: 'correct'
      });
    }

    // stats
    p.stats.totalSolved = (p.stats.totalSolved || 0) + 1;
    p.stats.totalCorrect = (p.stats.totalCorrect || 0) + (correct ? 1 : 0);
    p.stats.totalTimeSec = round((p.stats.totalTimeSec || 0) + time, 1);

    recompute(p, now);
    return p;
  }

  function startSession(profile, now) {
    var p = ensureProfile(profile);
    p.stats.sessions = (p.stats.sessions || 0) + 1;
    return p;
  }

  // ---------------------------------------------------------------- scoring
  function scoreFromTheta(theta) {
    var raw = 5 * Math.round((CONVERSION.A + CONVERSION.B * theta) / 5);
    return clamp(raw, 5, 495);
  }
  function round5(v) { return Math.round(v / 5) * 5; }

  function estimateScore(profile) {
    var p = ensureProfile(profile);
    var lcTheta = p.theta.LC, rcTheta = p.theta.RC;
    var lcSE = p.se.LC, rcSE = p.se.RC;
    var lcScore = scoreFromTheta(lcTheta);
    var rcScore = scoreFromTheta(rcTheta);
    var lcHalf = Z_90 * CONVERSION.B * lcSE;
    var rcHalf = Z_90 * CONVERSION.B * rcSE;
    var total = lcScore + rcScore;
    var totalHalf = Z_90 * CONVERSION.B * Math.sqrt(lcSE * lcSE + rcSE * rcSE);

    var lcEff = p.effN.LC, rcEff = p.effN.RC;
    var lcBandOnly = lcEff < 20 || (2 * lcHalf) > 150;
    var rcBandOnly = rcEff < 20 || (2 * rcHalf) > 150;
    var totalEff = lcEff + rcEff;
    var totalBandOnly = totalEff < 20 || (2 * totalHalf) > 150;

    return {
      label: '예상 점수(비공식)',
      provisional: true,
      lc: {
        score: lcScore,
        low: clamp(round5(lcScore - lcHalf), 5, 495),
        high: clamp(round5(lcScore + lcHalf), 5, 495),
        se: round(lcSE, 3), effN: round(lcEff, 2), bandOnly: lcBandOnly, theta: round(lcTheta, 3)
      },
      rc: {
        score: rcScore,
        low: clamp(round5(rcScore - rcHalf), 5, 495),
        high: clamp(round5(rcScore + rcHalf), 5, 495),
        se: round(rcSE, 3), effN: round(rcEff, 2), bandOnly: rcBandOnly, theta: round(rcTheta, 3)
      },
      total: {
        score: clamp(round5(total), 10, 990),
        low: clamp(round5(total - totalHalf), 10, 990),
        high: clamp(round5(total + totalHalf), 10, 990),
        bandOnly: totalBandOnly, effN: round(totalEff, 2)
      }
    };
  }

  // ---------------------------------------------------------------- weakness / gain
  function nkForSubType(subType, items) {
    var tagItems = items.filter(function (it) { return subTypeOf(it) === subType; });
    if (!tagItems.length) return 5;
    var byPart = {};
    tagItems.forEach(function (it) { var pt = partOf(it); byPart[pt] = (byPart[pt] || 0) + 1; });
    var n = 0;
    Object.keys(byPart).forEach(function (pt) {
      var part = Number(pt);
      var totalInPart = items.filter(function (it) { return partOf(it) === part; }).length || 1;
      var share = byPart[pt] / totalInPart;
      n += (BLUEPRINT[part] || 30) * share;
    });
    return n > 0 ? n : 5;
  }

  // All tags seen in mastery (or in bank), with Gain_k = -M_k * n_k * g
  function getTagRanking(profile, bank) {
    var p = ensureProfile(profile);
    var items = normalizeBank(bank);
    var rows = [];
    var keys = Object.keys(p.mastery);
    if (!keys.length && items.length) {
      var seenSub = {};
      items.forEach(function (it) { seenSub[subTypeOf(it)] = true; });
      keys = Object.keys(seenSub);
    }
    keys.forEach(function (key) {
      var m = p.mastery[key];
      if (!m) {
        rows.push({ subType: key, M: 0, se: 0, nEff: 0, attempts: 0, correct: 0, displayAccuracy: 0.5, verdict: 'unknown', label: '아직 판단하기 일러요', nk: nkForSubType(key, items), gain: 0 });
        return;
      }
      var nk = nkForSubType(key, items);
      var gain = -m.M * nk * G_PER_ITEM;
      rows.push(Object.assign({}, m, { nk: round(nk, 2), gain: round(gain, 1) }));
    });
    rows.sort(function (a, b) {
      // verified weak tags first by gain, then provisional/unknown by M ascending
      var aw = a.verdict === 'weak' ? 0 : 1, bw = b.verdict === 'weak' ? 0 : 1;
      if (aw !== bw) return aw - bw;
      if (aw === 0) return b.gain - a.gain;
      return a.M - b.M;
    });
    return rows;
  }

  function getWeakTags(profile, bank, limit) {
    var rows = getTagRanking(profile, bank).filter(function (r) { return r.verdict === 'weak'; });
    return rows.slice(0, limit || 3);
  }

  function getTrapPatterns(profile, now) {
    var p = ensureProfile(profile);
    var t = typeof now === 'number' ? now : Date.now();
    var counts = {};
    var counts7 = {};
    (p.trapHistory || []).forEach(function (e) {
      if (!e || !e.trapType) return;
      var age = t - e.at;
      if (age > 30 * DAY) return;
      counts[e.trapType] = counts[e.trapType] || { trapType: e.trapType, count30: 0, count7: 0, lastAt: e.at, items: [] };
      counts[e.trapType].count30 += 1;
      if (age <= 7 * DAY) counts[e.trapType].count7 += 1;
      if (e.at > counts[e.trapType].lastAt) counts[e.trapType].lastAt = e.at;
      if (counts[e.trapType].items.indexOf(e.itemId) < 0) counts[e.trapType].items.push(e.itemId);
    });
    return Object.keys(counts).map(function (k) {
      var c = counts[k];
      c.repeat = c.count30 >= 3 || c.count7 >= 2;
      return c;
    }).sort(function (a, b) { return b.count30 - a.count30; });
  }

  // ---------------------------------------------------------------- selection helpers
  function allocate(size, weights) {
    var keys = Object.keys(weights);
    var raw = keys.map(function (k) { return { k: k, v: size * weights[k] }; });
    var base = raw.map(function (o) { return { k: o.k, n: Math.floor(o.v), rem: o.v - Math.floor(o.v) }; });
    var sum = base.reduce(function (a, b) { return a + b.n; }, 0);
    base.sort(function (a, b) { return b.rem - a.rem; });
    var idx = 0;
    while (sum < size && base.length) {
      base[idx % base.length].n += 1;
      sum += 1;
      idx += 1;
    }
    var out = {};
    base.forEach(function (o) { out[o.k] = o.n; });
    return out;
  }

  function reviewDueSorted(profile, now) {
    return (profile.reviewQueue || [])
      .filter(function (e) { return e && e.dueAt <= now; })
      .sort(function (a, b) {
        var pa = REVIEW_PRIORITY[a.priority] == null ? 9 : REVIEW_PRIORITY[a.priority];
        var pb = REVIEW_PRIORITY[b.priority] == null ? 9 : REVIEW_PRIORITY[b.priority];
        if (pa !== pb) return pa - pb;
        return a.dueAt - b.dueAt;
      });
  }

  function seenSet(profile) {
    var set = {};
    Object.keys(profile.history || {}).forEach(function (id) {
      if (profile.history[id] && profile.history[id].timesSeen > 0) set[id] = true;
    });
    return set;
  }

  function expectedP(item, profile) {
    var sec = sectionOfPart(item.part);
    return probOfItem(item, profile.theta[sec]);
  }

  function typeAllocationForMini(size) {
    return allocate(size, { review: 0.2, weak: 0.4, challenge: 0.3, anchor: 0.1 });
  }

  // Mini test (default), weak focus, review, part practice, same-type practice
  function selectSession(bank, profile, options) {
    var opts = options || {};
    var items = normalizeBank(bank).filter(function (it) { return it && it.status === 'active'; });
    var p = ensureProfile(profile);
    var now = nowOf(opts);
    var rng = typeof opts.rng === 'function' ? opts.rng : Math.random;
    var mode = opts.mode || 'mini';
    var exclude = {};
    (opts.excludeIds || []).forEach(function (id) { exclude[id] = true; });
    var pool = items.filter(function (it) { return !exclude[it.id]; });
    var meta = {
      mode: mode,
      requestedSize: opts.size || (mode === 'weak' ? 5 : 10),
      generatedAt: now,
      theta: { LC: p.theta.LC, RC: p.theta.RC },
      weakTags: getWeakTags(p, items, 3).map(function (t) { return t.subType; }),
      recycled: 0,
      notes: []
    };

    if (mode === 'review') {
      var due = reviewDueSorted(p, now);
      var byId = {};
      items.forEach(function (it) { byId[it.id] = it; });
      var chosenReview = [];
      var limit = opts.size || 10;
      for (var i = 0; i < due.length && chosenReview.length < limit; i++) {
        var it = byId[due[i].itemId];
        if (!it || exclude[it.id]) continue;
        chosenReview.push({ item: it, reason: '간격 복습' });
      }
      meta.size = chosenReview.length;
      meta.nextDueAt = nextDueAt(p, now);
      if (!chosenReview.length) meta.emptyReason = 'no_due_review';
      return { items: chosenReview.map(function (r) { return Object.assign({}, r.item, { selectionReason: r.reason }); }), meta: meta };
    }

    if (mode === 'part') {
      var part = Number(opts.part);
      var partPool = pool.filter(function (it) { return partOf(it) === part; });
      var sizePart = opts.size || 10;
      var thetaSec = p.theta[sectionOfPart(part)];
      var seen0 = seenSet(p);
      var ranked = shuffle(partPool, rng).map(function (it) {
        var seen = seen0[it.id] ? 1 : 0;
        var pExp = probOfItem(it, thetaSec);
        var info = fisherInfo(it, thetaSec);
        return { it: it, seen: seen, pDist: Math.abs(pExp - 0.7), info: info };
      }).sort(function (a, b) {
        if (a.seen !== b.seen) return a.seen - b.seen;
        if (Math.abs(a.pDist - b.pDist) > 0.005) return a.pDist - b.pDist;
        return b.info - a.info;
      }).slice(0, sizePart).map(function (r) { return { item: r.it, reason: '파트 지정' }; });
      meta.part = part;
      meta.size = ranked.length;
      meta.breakdown = { '파트 지정': ranked.length };
      return { items: ranked.map(function (r) { return Object.assign({}, r.item, { selectionReason: r.reason }); }), meta: meta };
    }

    if (mode === 'weakTag') {
      var st = opts.subType;
      var weakTagPool = pool.filter(function (it) { return subTypeOf(it) === st; });
      var seenT = seenSet(p);
      weakTagPool = shuffle(weakTagPool, rng).sort(function (a, b) {
        var sa = seenT[a.id] ? 1 : 0, sb = seenT[b.id] ? 1 : 0;
        if (sa !== sb) return sa - sb;
        return fisherInfo(b, p.theta[sectionOfPart(b.part)]) - fisherInfo(a, p.theta[sectionOfPart(a.part)]);
      }).slice(0, opts.size || 5);
      meta.subType = st;
      meta.size = weakTagPool.length;
      meta.breakdown = { '약점 집중': weakTagPool.length };
      if (!weakTagPool.length) meta.emptyReason = 'no_items_for_subtype';
      return { items: weakTagPool.map(function (it) { return Object.assign({}, it, { selectionReason: '약점 집중' }); }), meta: meta };
    }

    if (mode === 'weak') {
      var sizeW = opts.size || 5;
      var seenW = seenSet(p);
      var weakTags = getWeakTags(p, items, 2);
      var chosenW = [];
      var usedW = {};
      function canW(it) {
        if (usedW[it.id]) return false;
        var tagCount = chosenW.filter(function (c) { return subTypeOf(c.item) === subTypeOf(it); }).length;
        return tagCount < 3;
      }
      function pRangeSelect(cands, lo, hi) {
        return cands.filter(function (it) { var pr = expectedP(it, p); return pr >= lo && pr <= hi; });
      }
      weakTags.forEach(function (tag) {
        var cands = shuffle(pool.filter(function (it) { return subTypeOf(it) === tag.subType && canW(it); }), rng);
        // unseen items of the weak tag first; seen ones only when the bank has no other item for that tag
        cands.sort(function (a, b) { var sa = seenW[a.id] ? 1 : 0, sb = seenW[b.id] ? 1 : 0; return sa - sb; });
        var picked = pRangeSelect(cands, 0.60, 0.75);
        if (picked.length < 2) picked = picked.concat(pRangeSelect(cands.filter(function (it) { return picked.indexOf(it) < 0; }), 0.55, 0.82));
        if (picked.length < 2) picked = picked.concat(cands.filter(function (it) { return picked.indexOf(it) < 0; }));
        picked = picked.sort(function (a, b) { return fisherInfo(b, p.theta[sectionOfPart(b.part)]) - fisherInfo(a, p.theta[sectionOfPart(a.part)]); });
        var take = Math.min(2, picked.length, sizeW - chosenW.length);
        for (var j = 0; j < take; j++) { chosenW.push({ item: picked[j], reason: '약점 집중' }); usedW[picked[j].id] = true; }
      });
      // fill the rest with high-information general items (or general when no weak tags exist yet)
      if (chosenW.length < sizeW) {
        var general = shuffle(pool.filter(function (it) { return !usedW[it.id] && !seenW[it.id]; }), rng).map(function (it) {
          var pr = expectedP(it, p);
          return { it: it, pDist: Math.abs(pr - 0.675), info: fisherInfo(it, p.theta[sectionOfPart(it.part)]) };
        }).sort(function (a, b) {
          if (Math.abs(a.pDist - b.pDist) > 0.02) return a.pDist - b.pDist;
          return b.info - a.info;
        });
        for (var g = 0; g < general.length && chosenW.length < sizeW; g++) {
          var cand = general[g].it;
          var tagCountG = chosenW.filter(function (c) { return subTypeOf(c.item) === subTypeOf(cand); }).length;
          if (tagCountG >= 3) continue;
          chosenW.push({ item: cand, reason: '적정 난도' });
          usedW[cand.id] = true;
        }
      }
      if (chosenW.length < sizeW) {
        // recycle least recently seen items
        var seenArr = JSON.parse(JSON.stringify(p.history || {}));
        var recycle = shuffle(pool.filter(function (it) { return !usedW[it.id] && seenArr[it.id]; }), rng).sort(function (a, b) {
          return (seenArr[a.id].lastAt || 0) - (seenArr[b.id].lastAt || 0);
        });
        for (var r = 0; r < recycle.length && chosenW.length < sizeW; r++) {
          chosenW.push({ item: recycle[r], reason: '적정 난도' });
          usedW[recycle[r].id] = true;
          meta.recycled += 1;
        }
      }
      if (!weakTags.length) meta.notes.push('아직 판정된 약점 유형이 없어 정보량이 큰 일반 문항으로 채웠어요.');
      if (meta.recycled) meta.notes.push('샘플 문제은행이 작아 이미 푼 문항 일부가 포함되었어요.');
      var outW = shuffle(chosenW, rng);
      meta.size = outW.length;
      meta.breakdown = countReasons(outW);
      return { items: outW.map(function (r) { return Object.assign({}, r.item, { selectionReason: r.reason }); }), meta: meta };
    }

    // ---------- default: mini test (today's 10 = LC 5 + RC 5)
    var size = opts.size || 10;
    var lcTarget = opts.lcCount != null ? opts.lcCount : Math.ceil(size / 2);
    var rcTarget = opts.rcCount != null ? opts.rcCount : size - lcTarget;
    var quota = typeAllocationForMini(size);
    var chosen = [];
    var used = {};
    var tagCount = {};
    var secCount = { LC: 0, RC: 0 };
    var seen = seenSet(p);
    var maxPerTag = 3;

    function secHasRoom(it) {
      var sec = sectionOfPart(it.part);
      return secCount[sec] < (sec === 'LC' ? lcTarget : rcTarget);
    }
    function tagHasRoom(it) {
      var st = subTypeOf(it);
      return (tagCount[st] || 0) < maxPerTag;
    }
    function add(it, reason) {
      chosen.push({ item: it, reason: reason });
      used[it.id] = true;
      var st = subTypeOf(it);
      tagCount[st] = (tagCount[st] || 0) + 1;
      secCount[sectionOfPart(it.part)] += 1;
    }
    function countReason(reason) { return chosen.filter(function (c) { return c.reason === reason; }).length; }
    function byIdMap() { var m = {}; items.forEach(function (it) { m[it.id] = it; }); return m; }
    var idMap = byIdMap();

    // 1) spaced review: due first, priority 착각 > 고질 > 일반 > 불안
    var dueList = reviewDueSorted(p, now);
    for (var d = 0; d < dueList.length && countReason('간격 복습') < quota.review; d++) {
      var revItem = idMap[dueList[d].itemId];
      if (!revItem || used[revItem.id] || exclude[revItem.id]) continue;
      if (!secHasRoom(revItem) || !tagHasRoom(revItem)) continue;
      add(revItem, '간격 복습');
    }

    // 2) weakness: top weak tags (Gain), expected p 0.60~0.75, up to 2 per tag
    var weakTags2 = getWeakTags(p, items, 2);
    for (var w = 0; w < weakTags2.length && countReason('약점 집중') < quota.weak; w++) {
      var tag = weakTags2[w].subType;
      var cands = pool.filter(function (it) {
        return subTypeOf(it) === tag && !used[it.id] && !seen[it.id] && secHasRoom(it) && tagHasRoom(it);
      });
      var inRange = cands.filter(function (it) { var pr = expectedP(it, p); return pr >= 0.60 && pr <= 0.75; });
      if (!inRange.length) inRange = cands.filter(function (it) { var pr = expectedP(it, p); return pr >= 0.55 && pr <= 0.82; });
      if (!inRange.length) inRange = cands;
      inRange = shuffle(inRange, rng).sort(function (a, b) {
        return fisherInfo(b, p.theta[sectionOfPart(b.part)]) - fisherInfo(a, p.theta[sectionOfPart(a.part)]);
      });
      var weakPick = Math.min(2, inRange.length, quota.weak - countReason('약점 집중'));
      for (var x = 0; x < weakPick; x++) add(inRange[x], '약점 집중');
    }

    function pickGeneral(targetReason, targetCount, opt) {
      var o = opt || {};
      var cands = pool.filter(function (it) {
        return !used[it.id] && !seen[it.id] && secHasRoom(it) && tagHasRoom(it);
      });
      var scored = shuffle(cands, rng).map(function (it) {
        var pr = expectedP(it, p);
        var info = fisherInfo(it, p.theta[sectionOfPart(it.part)]);
        return { it: it, p: pr, info: info, pDist: Math.abs(pr - 0.675) };
      });
      var good = scored.filter(function (s) { return s.p >= 0.60 && s.p <= 0.75; });
      if (good.length < targetCount) {
        var relaxed = scored.filter(function (s) { return s.p >= 0.50 && s.p <= 0.85; });
        if (relaxed.length > good.length) good = relaxed;
      }
      if (good.length < targetCount) good = scored;
      good.sort(function (a, b) {
        if (Math.abs(a.pDist - b.pDist) > 0.02) return a.pDist - b.pDist;
        return b.info - a.info;
      });
      if (o.anchor) {
        // prefer calibrated / confirmed anchor items; fall back to the closest, most informative unseen item
        good.sort(function (a, b) {
          var aa = isAnchorItem(a.it) ? 0 : 1, bb = isAnchorItem(b.it) ? 0 : 1;
          if (aa !== bb) return aa - bb;
          if (Math.abs(a.pDist - b.pDist) > 0.05) return a.pDist - b.pDist;
          return b.info - a.info;
        });
      }
      var added = 0;
      for (var i = 0; i < good.length && added < targetCount; i++) {
        var it = good[i].it;
        if (used[it.id] || !secHasRoom(it) || !tagHasRoom(it)) continue;
        add(it, targetReason);
        added += 1;
      }
      return added;
    }

    // 3) optimal challenge (60~75% expected p): 3 slots
    pickGeneral('적정 난도', quota.challenge);
    // 4) anchor item: 1 slot
    if (quota.anchor > 0) pickGeneral('기준 문항', quota.anchor, { anchor: true });
    // 5) fill whatever is left (e.g. when weakness quota could not be filled)
    var guard = 0;
    while (chosen.length < size && guard < size * 4) {
      guard += 1;
      var before = chosen.length;
      pickGeneral('적정 난도', size - chosen.length);
      if (chosen.length === before) break;
    }
    // 6) relax tag limit if the bank is tiny and we're still short
    guard = 0;
    while (chosen.length < size && guard < size * 4) {
      guard += 1;
      var poolRelaxed = shuffle(pool.filter(function (it) { return !used[it.id] && !seen[it.id] && secHasRoom(it); }), rng);
      if (!poolRelaxed.length) break;
      add(poolRelaxed[0], '적정 난도');
    }
    // 7) if unseen pool exhausted, recycle least recently seen items (prototype sample bank caveat)
    if (chosen.length < size) {
      var hist = p.history || {};
      guard = 0;
      while (chosen.length < size && guard < size * 4) {
        guard += 1;
        var recyclePool = pool.filter(function (it) { return !used[it.id] && secHasRoom(it); });
        if (!recyclePool.length) break;
        recyclePool.sort(function (a, b) {
          var la = (hist[a.id] && hist[a.id].lastAt) || 0;
          var lb = (hist[b.id] && hist[b.id].lastAt) || 0;
          return la - lb;
        });
        add(recyclePool[0], '적정 난도');
        meta.recycled += 1;
      }
      if (meta.recycled) meta.notes.push('샘플 문제은행이 작아 이미 푼 문항 ' + meta.recycled + '개가 포함되었어요.');
    }
    if (!weakTags2.length) meta.notes.push('아직 판정된 약점 유형이 없어 약점 몫을 정보량이 큰 일반 문항으로 채웠어요.');

    // balance: if one section is short and the other over target, try swap-free note
    var lcItems = chosen.filter(function (c) { return sectionOfPart(c.item.part) === 'LC'; });
    var rcItems = chosen.filter(function (c) { return sectionOfPart(c.item.part) === 'RC'; });
    var ordered = shuffle(lcItems, rng).concat(shuffle(rcItems, rng));

    meta.size = ordered.length;
    meta.requestedSize = size;
    meta.lcCount = lcItems.length;
    meta.rcCount = rcItems.length;
    meta.breakdown = countReasons(ordered);
    meta.quota = quota;
    meta.weakTags = weakTags2.map(function (t) { return t.subType; });
    return { items: ordered.map(function (r) { return Object.assign({}, r.item, { selectionReason: r.reason }); }), meta: meta };
  }

  function countReasons(list) {
    var out = {};
    list.forEach(function (r) { out[r.reason] = (out[r.reason] || 0) + 1; });
    return out;
  }

  function nextDueAt(profile, now) {
    var due = (profile.reviewQueue || []).map(function (e) { return e.dueAt; }).filter(function (t) { return t > now; });
    return due.length ? Math.min.apply(null, due) : null;
  }

  function buildMiniTest(bank, profile, options) {
    var o = options || {};
    return selectSession(bank, profile, {
      size: o.size || 10,
      mode: 'mini',
      now: o.now,
      rng: o.rng,
      excludeIds: o.excludeIds,
      lcCount: o.lcCount,
      rcCount: o.rcCount
    });
  }

  // ---------------------------------------------------------------- custom mini mock test
  var BANDS = {
    auto: { key: 'auto', label: '자동 맞춤', range: null },
    intro: { key: 'intro', label: '입문 500~600', range: [1, 2] },
    mid: { key: 'mid', label: '중급 650~750', range: [2, 3] },
    high: { key: 'high', label: '고급 800~950+', range: [4, 5] }
  };

  function buildMockTest(bank, profile, config, rng) {
    var cfg = config || {};
    var items = normalizeBank(bank).filter(function (it) { return it && it.status === 'active'; });
    var p = ensureProfile(profile);
    var random = typeof rng === 'function' ? rng : Math.random;
    var count = clamp(parseInt(cfg.count, 10) || 10, 1, 50);

    var parts;
    if (Array.isArray(cfg.parts) && cfg.parts.length) {
      parts = cfg.parts.map(Number).filter(function (n) { return n >= 1 && n <= 7; });
      parts = parts.filter(function (n, i) { return parts.indexOf(n) === i; });
    }
    if (!parts || !parts.length) {
      if (cfg.scope === 'lc') parts = [1, 2, 3, 4];
      else if (cfg.scope === 'rc') parts = [5, 6, 7];
      else parts = [1, 2, 3, 4, 5, 6, 7];
    }
    var exclude = {};
    (cfg.excludeIds || []).forEach(function (id) { exclude[id] = true; });
    var pool = items.filter(function (it) { return parts.indexOf(partOf(it)) >= 0 && !exclude[it.id]; });
    var excludeSeen = cfg.excludeSeen === true;
    var seen = seenSet(p);
    if (excludeSeen) pool = pool.filter(function (it) { return !seen[it.id]; });

    var bandKey = BANDS[cfg.band] ? cfg.band : 'auto';
    var band = BANDS[bandKey];
    var notices = [];
    var bandMatched = pool.length;
    var candidates = pool;
    var diffCenter = null;

    if (band.range) {
      diffCenter = (band.range[0] + band.range[1]) / 2;
      var inBand = pool.filter(function (it) {
        var d = Number(it.difficulty) || 3;
        return d >= band.range[0] && d <= band.range[1];
      });
      bandMatched = inBand.length;
      if (inBand.length >= count) {
        candidates = inBand;
      } else {
        candidates = pool;
        if (inBand.length < count) {
          notices.push('선택한 난도 대역(' + band.label + ') 문항이 ' + inBand.length + '개뿐이라 일부는 가장 가까운 난도로 채웠어요.');
        }
      }
    }

    var weakSet = {};
    getWeakTags(p, items, 3).forEach(function (t) { weakSet[t.subType] = true; });
    var scored = shuffle(candidates, random).map(function (it) {
      var sec = sectionOfPart(it.part);
      var pr = probOfItem(it, p.theta[sec]);
      var closeness;
      if (band.range) closeness = Math.abs((Number(it.difficulty) || 3) - diffCenter);
      else closeness = Math.abs(pr - 0.675);
      return { it: it, closeness: closeness, weak: weakSet[subTypeOf(it)] ? 0 : 1, info: fisherInfo(it, p.theta[sec]) };
    });
    scored.sort(function (a, b) {
      if (!band.range && a.weak !== b.weak) return a.weak - b.weak;
      if (Math.abs(a.closeness - b.closeness) > 0.02) return a.closeness - b.closeness;
      return b.info - a.info;
    });
    var chosen = scored.slice(0, Math.min(count, scored.length)).map(function (s) { return s.it; });

    var clamped = chosen.length < count;
    if (clamped) {
      notices.push('현재 샘플 문제은행에 조건에 맞는 문항이 ' + pool.length + '개뿐이라 ' + chosen.length + '문항으로 조정했어요.');
    }
    var timeLimitSec = chosen.reduce(function (sum, it) { return sum + (Number(it.timeTargetSec) || 20); }, 0);

    return {
      items: chosen.map(function (it) { return Object.assign({}, it, { selectionReason: '모의고사 출제' }); }),
      meta: {
        requestedCount: count,
        count: chosen.length,
        parts: parts,
        scope: cfg.scope || 'custom',
        band: bandKey,
        bandLabel: band.label,
        bandRange: band.range,
        bandMatched: bandMatched,
        difficultyCenter: diffCenter,
        timeLimitSec: timeLimitSec,
        clamped: clamped,
        notices: notices,
        generatedAt: Date.now()
      }
    };
  }

  // ---------------------------------------------------------------- difficulty helpers
  // In-session difficulty sliding: 3 consecutive correct -> +1, 2 consecutive wrong -> -1
  function nextDifficulty(currentDiff, streak) {
    var correct = 0, wrong = 0;
    if (typeof streak === 'number') {
      if (streak > 0) correct = streak; else wrong = -streak;
    } else if (streak && typeof streak === 'object') {
      correct = Number(streak.correct) || 0;
      wrong = Number(streak.wrong) || 0;
    }
    var d = clamp(Math.round(Number(currentDiff) || 3), 1, 5);
    if (correct >= 3) d += 1;
    else if (wrong >= 2) d -= 1;
    return clamp(d, 1, 5);
  }

  function difficultyFromWrongRate(wrongRate) {
    var c = 1 - wrongRate;
    if (c >= 0.785) return 1;
    if (c >= 0.66) return 2;
    if (c >= 0.54) return 3;
    if (c >= 0.415) return 4;
    return 5;
  }

  // Difficulty recalibration (spec p.4): >=30 first attempts -> provisional, >=100 -> confirmed.
  function recalibrateDifficulty(item) {
    if (!item || typeof item !== 'object') return item;
    var stats = item.stats || {};
    var attempts = Number(stats.attempts) || 0;
    if (attempts < 30) return item;
    var rate = typeof stats.correctRate === 'number' ? stats.correctRate : null;
    if (rate == null && typeof stats.correctCount === 'number') rate = stats.correctCount / Math.max(1, attempts);
    if (rate == null) return item;
    var wrongRate = 1 - rate;
    var cur = clamp(Math.round(Number(item.difficulty) || 3), 1, 5);
    var predictedWrong = predictedWrongRate(item);
    var gap = wrongRate - predictedWrong;
    var confirmed = attempts >= 100;
    var newDiff = cur;
    if (confirmed) {
      newDiff = difficultyFromWrongRate(wrongRate);
    } else if (Math.abs(gap) > 0.15) {
      newDiff = clamp(cur + (gap > 0 ? 1 : -1), 1, 5);
    }
    var out = Object.assign({}, item, { difficulty: newDiff });
    out.stats = Object.assign({}, stats, {
      calibration: confirmed ? 'confirmed' : 'provisional',
      calibratedDifficulty: newDiff,
      calibrationGap: round(gap, 3),
      calibrationFlag: Math.abs(gap) > 0.15
    });
    return out;
  }

  // ---------------------------------------------------------------- battle Elo
  function battleElo(rating, opponentRating, score, gamesPlayed) {
    var r = Number(rating) || 1000;
    var o = Number(opponentRating) || 1000;
    var s = clamp(Number(score) || 0, 0, 1);
    var games = Number(gamesPlayed) || 0;
    var K = games < 30 ? 32 : 16;
    var expected = 1 / (1 + Math.pow(10, (o - r) / 400));
    var next = Math.round(r + K * (s - expected));
    return { rating: next, delta: next - r, K: K, expected: round(expected, 4) };
  }

  // ---------------------------------------------------------------- public API
  return {
    // constants
    DAY: DAY,
    REVIEW_INTERVALS: REVIEW_INTERVALS,
    MIN_VALID_N: MIN_VALID_N,
    CONVERSION: CONVERSION,
    BLUEPRINT: BLUEPRINT,
    G_PER_ITEM: G_PER_ITEM,
    BANDS: BANDS,
    // profile & updates
    createProfile: createProfile,
    ensureProfile: ensureProfile,
    updateProfile: updateProfile,
    startSession: startSession,
    recompute: recompute,
    // scoring / diagnostics
    estimateScore: estimateScore,
    scoreFromTheta: scoreFromTheta,
    getTagRanking: getTagRanking,
    getWeakTags: getWeakTags,
    getTrapPatterns: getTrapPatterns,
    nkForSubType: nkForSubType,
    // selection
    selectSession: selectSession,
    buildMiniTest: buildMiniTest,
    buildMockTest: buildMockTest,
    reviewDueSorted: reviewDueSorted,
    nextDueAt: nextDueAt,
    // item helpers
    probOfItem: probOfItem,
    fisherInfo: fisherInfo,
    itemParams: itemParams,
    nextDifficulty: nextDifficulty,
    recalibrateDifficulty: recalibrateDifficulty,
    // battle
    battleElo: battleElo
  };
});

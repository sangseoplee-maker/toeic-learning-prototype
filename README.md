# 토익 학습 프로토타입 (웹 데모)

TOEIC LC·RC 전 파트를 미리 체험해 보는 정적 웹 프로토타입입니다. `index.html`을 열면 바로 동작하며 서버나 설치가 필요 없습니다.

## 테스트 방법

- 위 페이지 주소를 브라우저(PC·모바일)에서 열면 됩니다.
- 풀이 기록·진도·오답 노트 등은 **사용하는 각자의 브라우저 `localStorage`에만 저장**됩니다. 서버로 전송되지 않으며, 다른 사람이나 다른 기기와 공유되지 않습니다.
- 브라우저의 시크릿 모드나 저장 데이터 삭제로 기록이 사라질 수 있습니다.

## 구성

- 문제은행: `bank.js` (샘플 21문항 — Part 1~7)
- 화면·로직: `index.html`, `selector.js`
- Part 1 사진 2장, LC 음성 MP3 11개

모든 문항·음성 스크립트·사진은 프로토타입용으로 새로 작성·생성한 오리지널 자료이며, ETS 또는 TOEIC 공식 기출 자료가 아닙니다. 'TOEIC'은 Educational Testing Service(ETS)의 등록상표입니다.

폰트: [Pretendard](https://github.com/orioncactus/pretendard) (jsDelivr CDN)

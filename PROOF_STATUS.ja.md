# 証明の状況

（英語版：PROOF_STATUS.md）

フェーズ1（検査1〜5）、フェーズ3（検査6：自己交差）、検査7（1点で接する頂点）と検査8（外向き）の証明はすべて完了。`sorry` は残っていない。
独自の `axiom` もない。

主定理（`lean/MeshCheck/Proofs/Main.lean`）:

```lean
theorem check_correct (m : Mesh) : (check m).Correct m
theorem check_ok_iff  (m : Mesh) : (check m).ok = true ↔
  m.Watertight ∧ m.NoSelfIntersection ∧ m.NoPinchedVertices ∧ m.Outward
```

`--max-pairs n`（`checkCapped`）では、報告は検査6の一覧を先頭 `n` 組に切った `check` の報告で、
まだあるかを示す印がつく（`checkCapped_eq`）。挙げた組はどれも交わる（`checkCapped_sound`）。
切られなければ `check` の報告そのもの（`checkCapped_complete`）。`n ≥ 1` なら判定は `check` と同じ
（`checkCapped_ok`）。

プログラムはメッシュを `CMesh`（`Check/Compact.lean`）として持つ。各座標はその double のビット列で
1 頂点 24 バイト、点は検査が読むところでだけ作る。プログラムの報告は `check c.toMesh` そのもので
（`Proofs/Compact.lean` の `CMesh.check_eq`、`CMesh.checkCapped_eq`）、`c.toMesh` はビット列が表す
メッシュ。したがって `CMesh.check_correct : c.check.Correct c.toMesh`。

`Report.Correct`（`lean/MeshCheck/Spec/Report.lean`）は次をすべて含む。

| 項目 | 判定の同値（健全性＋完全性） | 違反箇所の一覧が仕様の集合と完全に一致（重複なし） |
|---|---|---|
| 1. インデックス妥当性 | `check1 ↔ IndicesValid` | 範囲外の面、番号が重複する面 |
| 2. 退化面なし | `check2 ↔ NoDegenerateFaces` | 退化面 |
| 3. 辺の多様体性 | `check3 ↔ EdgeManifold` | 境界辺、非多様体辺（それぞれ辺上の面番号つき） |
| 4. 向きの一貫性 | `check4 ↔ OrientationConsistent` | 2回以上たどられる有向辺（面番号つき） |
| 5. 水密性 | `check5 ↔ Watertight` | — |
| 6. 自己交差なし | `check6 ↔ NoSelfIntersection` | 交差する面の組 `(k₁, k₂)` |
| 7. 1点で接する頂点なし | `check7 ↔ NoPinchedVertices` | 周りの面が2つ以上の扇に分かれる頂点 |
| 8. 外向き | `check8 ↔ Outward`、`volumeSign = qsign volume6` | — |
| 全体 | `ok ↔ Watertight ∧ NoSelfIntersection ∧ NoPinchedVertices ∧ Outward` | — |
| 警告：孤立頂点 | — | 孤立頂点 |

依存する公理は Lean 標準の3つだけ（`lean/Tools/Axioms.lean` で確認）:
`propext`, `Classical.choice`, `Quot.sound`。

## フェーズ5：四面体メッシュ（Lean のみ）

`theorem tetCheck_correct (m : TetMesh) : (tetCheck m).Correct m`（`Proofs/Tet.lean`）。
仕様は `Spec/Tet.lean`：T1 番号、T2 体積正、T3 面を3つ以上の四面体が共有しない、
T4 共有面の両側に分かれる、T5 境界面（外向き）が曲面検査1〜8をすべて通る（証明済みの `check` を再利用）。
入力は Gmsh MSH 2.x / 4.1 ASCII（`Parse/Msh.lean`、信頼部分）。Rust 版（証明なし）は差分テストで一致を確認。

## ファイル

- `Proofs/SpecLemmas.lean`：仕様だけについての補題。各判定 ⇔ 違反集合が空。
  `Watertight` の「境界辺0本」は `EdgeManifold` から従う（`watertight_iff`）。
- `Proofs/Group.lean`：ハッシュマップによるグループ化（`group`, `groups`。四面体の面）の正しさ。
- `Proofs/Runs.lean`：ソートによる辺のグループ化の正しさ。（辺, 面）を一つの数 `(a·w + b)·f + k` に
  詰め、その配列をソートし（`Array.mergeSort`）、同じ辺の連なりとして読む（`runsWhere`）。ソート済みの
  列の連なりは、ちょうど各辺とちょうどその面になる（`listsWithFaces_runs`）。検査 7 のファンも同じ方法で、
  `v·f + k` に詰めた角から集める（`runs_packed`, `pinched_spec`）。
- `Proofs/Checker.lean`：検査1〜5と警告。面番号の対応、Bool 判定と仕様の一致、
  辺の面リストに重複がないこと（面の3辺が互いに異なることから）。
- `Proofs/Linear.lean`：線形制約の厳密な実行可能性判定（代入と Fourier–Motzkin 消去）
  `Lin.feasible cs = true ↔ ∃ x, Sat cs x`。
- `Proofs/Geometry.lean`：交差の仕様を座標の言葉に直す（`intersect_iff`）。重心座標の一意性
  （非退化な面）、分離する一次関数による「交わらない」証明書の健全性（`not_meets_of_cert`）、
  「共有部分の外で交わる ⇔ 共有していない角ごとの線形計画のどれかが実行可能」（`meets_iff_lp`）。
  面の交わりは逆向きに見ても同じ（`intersect_comm`。一方の面の共有部分の点は、重みを同じ番号の角に
  移せばもう一方の面の共有部分の点になる）。
- `Proofs/Tree.lean`：包含ボックスと BVH。どんな形の木でも、整合した木への問い合わせは箱が重なる
  要素をちょうど返し（`query_eq`）、`build` は整合した木を作り要素を並べ替えるだけ
  （`build_wf`, `build_items_perm`）。三角形はその包含ボックスに入る（`triBox_contains`）。
  よって候補の取りこぼしはない。
- `Proofs/Intersect.lean`：整数証明書の健全性（`certOk_sound`。試す方向は各面の法線と辺の法線、
  さらに組ごとに相手の面の法線、共有頂点まわりで傾けた平面、両方の辺の外積。どの方向でも検証してから使うので、
  方向の選び方は正しさに関係しない）、頂点を共有しない面の辺の判定（`sideMeets_sound`。一方の辺が他方を
整数の体積の符号で貫くとき、その体積自体が共通点の重みになる。2つの多項式恒等式 `vol_sum`・`vol_point` による。
最初に試し、「交わる」という答えだけを使う）、残りを求めずに先頭 `n` 組だけを求めること
（`selfIntersectionsCapped_eq`。`flatMapTake_eq`：順に区切って途中でやめる）、1組の判定の正しさ
  （`intersects_iff`）、先の面の平面を組ごとでなく一度だけ求めて先に試し、共有する角は 0 とすること
  （`apartFrom_sound`。`intersect_comm` による。`intersectsNear_eq`）、比べる面の集合（`mem_goodFaces`）、組の一覧の完全一致と重複なし
  （`selfIntersectionsOf_spec`。木は箱を粗い整数単位に外向きに丸めて比べ、重なる箱は丸めても重なる：
  `Box.overlaps_coarse`）、座標を2の冪倍しても答えが変わらないこと
  （`scale_selfIntersections`）、それらをまとめた `selfIntersections_spec`。
- `Proofs/Fan.lean`：検査7と8。頂点ごとの扇（他の2つの角の組の一覧）を、共有する角でたどれる面を
  ハッシュ集合で1段ずつ広げて集める。広げても増えなくなった集合は隣接について閉じており
  （`closed_of_stable`）、各段で増えた面の数を数えて回数の上限内に必ず止まる（`reach_spec`）。
  よって「扇が割れる ⇔ 最初の面から届かない面がある ⇔ 仕様の `pinchedVertices`」（`pinched_spec`）。
  検査8は体積の和を畳み込みで計算したものが仕様の和に等しいこと（`volumeSign_spec`）。
- `Proofs/Checker.lean`：検査3は辺を整列した番号の組 `(min, max)` で集め（`edgeKeys`）、
  仕様の順序なし対 `s(a, b)` と1対1に対応させる（`mem_edgeKeys`, `listsWithFaces_unordered`）。
- `Proofs/Main.lean`：主定理。
- `Proofs/Sanity.lean`：仕様が意図どおりの意味を持つことの確認（定義の書き間違いがあれば通らない定理）。
  メッシュを平行移動しても判定は変わらない（`ok_translate`）。閉じたメッシュの有向辺は逆向きの対に
  なる（`swap_mem_sides`）ので、囲む体積は原点の位置によらない（`volume6_translate`）。全部の面を
  裏返すと体積の符号が逆になり（`volume6_flip`）、裏返したメッシュは検査8で NG になる（`outward_flip`）。

## 並列計算

面や四面体ごとの重い計算（比べる面の準備、箱、自己交差の判定、退化・範囲の判定、体積）は、
リストを小分けにして `Task` で並列に計算し、順に連結する（`Check/Par.lean`）。BVH の構築は
大きな部分木の片方を `Task` で作る（`par2`）。値としては普通の
`List.map` などと同じであることを証明し（`parMap_eq`、`par2_eq` など、`Proofs/Par.lean`）、各証明の最初で
書き換える。

## 検査プログラムと Mathlib

検査プログラム（`Check/`, `Parse/`, `Main.lean` と、それが使う `Spec/Mesh.lean`・`Volume.lean`・
`Output.lean`・`TetMesh.lean`）は Mathlib を import しない。証明は同じ定義について、Mathlib を
import した `Proofs/` で行う。プログラムに Mathlib と Lean のコンパイラが入らないので、実行ファイルは
94MB から約4MB になった。

## 確認方法

`scripts/check_all.sh`：ビルド、axiom の表示、`sorry`/`axiom` の検索、全テストを実行する。

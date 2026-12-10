# 証明の状況

フェーズ1の証明はすべて完了。`sorry` は残っていない。独自の `axiom` もない。

主定理（`lean/MeshCheck/Proofs/Checker.lean`）:

```lean
theorem check_correct (m : Mesh) : (check m).Correct m
theorem check_ok_iff  (m : Mesh) : (check m).ok = true ↔ m.Watertight
```

`Report.Correct`（`lean/MeshCheck/Spec/Report.lean`）は次をすべて含む。

| 項目 | 判定の同値（健全性＋完全性） | 違反箇所の一覧が仕様の集合と完全に一致（重複なし） |
|---|---|---|
| 1. インデックス妥当性 | `check1 ↔ IndicesValid` | 範囲外の面、番号が重複する面 |
| 2. 退化面なし | `check2 ↔ NoDegenerateFaces` | 退化面 |
| 3. 辺の多様体性 | `check3 ↔ EdgeManifold` | 境界辺、非多様体辺（それぞれ辺上の面番号つき） |
| 4. 向きの一貫性 | `check4 ↔ OrientationConsistent` | 2回以上たどられる有向辺（面番号つき） |
| 5. 水密性 | `check5 ↔ Watertight`（全体判定 `ok`） | — |
| 警告：孤立頂点 | — | 孤立頂点 |

依存する公理は Lean 標準の3つだけ（`lean/Tools/Axioms.lean` で確認）:
`propext`, `Classical.choice`, `Quot.sound`。

## ファイル

- `Proofs/SpecLemmas.lean`：仕様だけについての補題。各判定 ⇔ 違反集合が空。
  `Watertight` の「境界辺0本」は `EdgeManifold` から従う（`watertight_iff`）。
- `Proofs/Group.lean`：ハッシュマップによる辺のグループ化（`group`, `groups`）の正しさ。
- `Proofs/Checker.lean`：面番号の対応、Bool 判定と仕様の一致、辺の面リストに重複がないこと
  （面の3辺が互いに異なることから）、主定理。

## 確認方法

`scripts/check_all.sh`：ビルド、axiom の表示、`sorry`/`axiom` の検索、全テストを実行する。

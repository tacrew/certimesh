# 信頼している部分（証明の対象外）

証明が保証するのは「`check : Mesh → Report` が仕様どおりの結果を返す」ことまで。
次の部分はその外側で、証明なしに信頼している。

## 1. 仕様そのもの（`lean/MeshCheck/Spec/`）

「正しいメッシュ」の定義が意図どおりかどうかは、人が読んで確認するしかない。
約260行と短く保っている。

## 2. OBJ パーサー（`lean/MeshCheck/Parse/Obj.lean`）

テキストから `Mesh`（頂点の座標と面の頂点番号）を作る部分。証明していない。
読み方は QUESTIONS.md Q10〜Q14 のとおり。
テスト：`tests/obj_syntax.obj`（`v/vt/vn` 形式、負の番号、コメント、無視する行）、`tests/quad.obj`。

## 3. 10進 → double の丸め（`lean/MeshCheck/Parse/Binary64.lean`）

座標の文字列を「最も近い double の正確な値」（有理数）に変換する部分。証明していない。

- Lean の `Float` もビット列の解釈も使っていない。10進を正確な有理数として読み、
  最近接・偶数丸め（IEEE-754 の既定）で binary64 に丸める処理を、有理数演算だけで書いている。
- テスト：`scripts/test_binary64.py` で Python の `float()`（正しく丸める）と約2万件を突き合わせ、
  一致を確認している。ランダムな double、隣り合う double のちょうど中間（偶数丸めの境目）、
  オーバーフローの境目、非正規化数を含む。
- `-0.0` は 0 として扱う（有理数に符号付きゼロはなく、検査結果にも影響しない）。

## 4. CLI の出力（`lean/MeshCheck/Main.lean`）

`check` の結果を人が読む形式と JSON に整形する部分。判定と一覧は `check` の値をそのまま
出しているが、整形自体（例：人が読む形式の20件での打ち切り、辺を `(min, max)` で表示）は
証明していない。終了コードは `ok` から決めている。

## 5. Lean とその実行環境

- Lean 4 のカーネル（証明の検査）と、標準の3公理（`propext`, `Classical.choice`, `Quot.sound`）。
- コンパイラと実行時ライブラリ：`check` は Lean の定義どおりにコンパイルされて動くと信頼している。
  特に `Nat`/`Int` の多倍長演算（GMP）、`Array`、`Std.HashMap`、`List.mergeSort` の
  実行時の実装（`@[csimp]` で置き換えられるものは、置き換えの正しさが証明済み）。
- Mathlib v4.36.0（`ℚ`, `Sym2`, `Set.ncard` などの定義）。

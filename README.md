# meshcheck

三角形サーフェスメッシュ（OBJ）の妥当性を検査し、判定が正しいことを Lean 4 で証明した検査器。
座標は IEEE-754 double として読み、その正確な値（有理数）で計算する。検査中は一切丸めない。

検査：1. 頂点番号が範囲内で面の中で重複しない　2. 退化面がない　3. どの辺もちょうど2枚の面が共有
4. 向きが一貫している　5. 水密（1〜4 かつ境界辺なし）　6. 自己交差がない（共有する角・辺以外で
面どうしが触れない）。全体判定は 5 かつ 6。意味の細部は `QUESTIONS.md`。

```
cd lean && lake exe cache get && lake build meshcheck
lake exe meshcheck model.obj          # 人が読む形式
lake exe meshcheck --json model.obj   # JSON
```

終了コード：0 = OK、1 = NG、2 = 入力エラー。

| ファイル | 内容 |
|---|---|
| `lean/MeshCheck/Spec/` | 仕様（正しいメッシュの定義と、検査器が約束すること） |
| `lean/MeshCheck/Check/` | 実行する検査関数 |
| `lean/MeshCheck/Proofs/` | 正しさの証明（主定理 `check_correct`） |
| `lean/MeshCheck/Parse/` | OBJ パーサーと 10進 → double の丸め（信頼部分） |
| `lean/MeshCheck/Main.lean` | CLI |
| `tests/` | テスト用 OBJ と期待結果（`expected.json`） |
| `scripts/` | テスト実行、浮動小数点版の比較用チェッカー |
| `PROOF_STATUS.md` / `TRUSTED_BASE.md` / `QUESTIONS.md` / `DEMO.md` | 証明の状況 / 信頼部分 / 仕様の決定事項 / 浮動小数点版との比較 |

Lean 版の速さ：10万面のトーラスで約13秒、10万面の平らな格子で約10秒（検査6が大半）。

## Rust 版（フェーズ2・3）

`rust/` は同じ検査の高速版（10万面のトーラスで約0.3秒、平らな格子で約0.5秒）。**証明はない**。正しさは
`scripts/difftest.py` で Lean 版と突き合わせて確かめる（ランダムな入力と際どい入力で、JSON・
人が読む出力・終了コード・エラーメッセージが完全に一致すること）。

```
cd rust && cargo build --release
target/release/meshcheck-rs [--json] model.obj      # CLI（Lean 版と同じ出力）
```

- C ABI：`rust/capi/include/meshcheck.h`、`libmeshcheck.so` / `libmeshcheck.a`。例は `rust/capi/examples/smoke.c`。
- Python：`cd rust/python && maturin build --release` で wheel（abi3、Python 3.10 以上）。
  `meshcheck.check(vertices, faces, base=0)`、`meshcheck.check_obj(path)`。結果は `--json` と同じ dict。
- 厳密計算：外積が 0 かどうか、点が平面・直線のどちら側か（orient2d / orient3d）を、浮動小数点の
  フィルタ（Shewchuk の誤差上界）で決まらないときだけ多倍長整数で正確に計算する。指数が極端な
  座標は常に多倍長で計算する。自己交差は分離する半空間で素早く否定し、残りを厳密な線形計画で決める。

全部の確認：`scripts/check_all.sh [--large]`（`--large` は10万面のトーラスで時間も測る）。

## メモ（フェーズ4以降の案、未着手）

- Blender アドオンに MCP を付ける：アドオンが Blender 内でローカルソケットを開き、別プロセスの
  MCP サーバーが中継する方式（`blender-mcp` と同じ構成）。「選択中のメッシュを検査し、違反した面を
  選択状態にする」ツールを出せば、Claude から Blender のメッシュを検査できる。

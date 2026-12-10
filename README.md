# meshcheck

三角形サーフェスメッシュ（OBJ・STL）の妥当性を検査し、判定が正しいことを Lean 4 で証明した検査器。
座標は IEEE-754 double として読み、その正確な値（有理数）で計算する。検査中は一切丸めない。
直すことはせず、どこがなぜ悪いかを漏れなく正確に報告することに特化している。

検査：1. 頂点番号が範囲内で面の中で重複しない　2. 退化面がない　3. どの辺もちょうど2枚の面が共有
4. 向きが一貫している　5. 水密（1〜4 かつ境界辺なし）　6. 自己交差がない（共有する角・辺以外で
面どうしが触れない）　7. 1点で接する頂点がない（頂点の周りの面が1つの扇としてつながる）
8. 面が外を向いている（囲む体積が正。裏返し・厚みゼロを検出）。全体判定は 5〜8 すべて。
意味の細部は `QUESTIONS.md`。

STL はバイナリと ASCII の両方を読む。STL には頂点の共有がないので、座標が完全に一致する角を
1つの頂点にまとめてから検査する（少しでもずれた角はまとめない。その隙間は穴として報告される）。

四面体メッシュ（CAE 用、Gmsh の `.msh`）も検査できる：T1 節点番号、T2 体積が正、T3 3つ以上の四面体が
共有する面がない、T4 隣り合う四面体が共有面の両側にある、T5 境界面が上の曲面検査1〜8をすべて通る。

```
lake exe meshcheck [--json] model.msh
```

```
cd lean && lake exe cache get && lake build meshcheck
lake exe meshcheck model.obj          # 人が読む形式
lake exe meshcheck --json model.stl   # JSON
```

終了コード：0 = OK、1 = NG、2 = 入力エラー。

| ファイル | 内容 |
|---|---|
| `lean/MeshCheck/Spec/` | 仕様（正しいメッシュの定義と、検査器が約束すること） |
| `lean/MeshCheck/Check/` | 実行する検査関数 |
| `lean/MeshCheck/Proofs/` | 正しさの証明（主定理 `check_correct`） |
| `lean/MeshCheck/Parse/` | OBJ・STL・MSH パーサーと 10進 → double の丸め（信頼部分） |
| `lean/MeshCheck/Main.lean` | CLI |
| `tests/` | テスト用 OBJ・STL・MSH と期待結果（`expected.json`） |
| `scripts/` | テスト実行、浮動小数点版の比較用チェッカー |
| `PROOF_STATUS.md` / `TRUSTED_BASE.md` / `QUESTIONS.md` / `DEMO.md` | 証明の状況 / 信頼部分 / 仕様の決定事項 / 浮動小数点版との比較 |

Lean 版の速さ：10万面のトーラスで約13秒、10万面の平らな格子で約10秒（検査6が大半）、
20万要素の四面体メッシュで約10秒。

## Rust 版（フェーズ2・3）

`rust/` は同じ検査の高速版（10万面のトーラスで約0.3秒、平らな格子で約0.5秒、20万要素の四面体で約0.7秒）。
**証明はない**。四面体（`.msh`）は CLI だけ対応（C ABI・Python は曲面のみ）。正しさは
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

## Blender アドオン（フェーズ4）

`blender/meshcheck/` は Blender 4.2 以降の拡張機能（extension）。Rust 版の Python wheel を同梱する。

```
scripts/build_blender.sh          # blender/dist/ に Linux 用と Windows 用の zip を作る
scripts/build_blender.sh --test   # さらに見つかった全 Blender（ヘッドレス）に入れてテスト
```

- 対応：Linux x64・Windows x64、Blender 4.2 LTS 以降。Blender 4.2.23 と 5.0.1 の Linux 版・Windows 版の
  4通りで `blender/tests/` が通ることを確認済み（Windows 版は WSL から実行）。macOS は未対応。
- Windows 用 wheel は Linux 上で zig を使ってクロスビルドする（`pip install ziglang`、Rust の
  `x86_64-pc-windows-gnu` ターゲット）。Linux 用は manylinux2014（glibc 2.17 以降）。
- インストール：Blender の 編集 › プリファレンス › 拡張機能 › 「ディスクからインストール」で zip を選ぶ。
- 使い方：3D ビューのサイドバー（N）の「Mesh Check」タブ、またはオブジェクトメニューの「Check Mesh」。
  各検査の件数が出て、違反した面・辺・頂点をボタン1つで選択できる（編集モードに入る）。
- 検査するのは Blender が三角形分割したメッシュ（`loop_triangles`。エクスポート時の三角形化と同じ）。
  座標は Blender が持つ float32 の値そのもの（正確に double に入るので丸めはない）。
  「Apply Modifiers」でモディファイア適用後のメッシュも検査できる。100万三角形で約4秒。
- 選択は Blender のポリゴン・辺・頂点の番号に戻して行う。四角形の中の対角線のように Blender の辺に
  ない辺は選択できない。

### Claude から使う（MCP）

アドオン自体はソケットを開かない。Blender 内で Python を実行できる MCP サーバー（`blender-mcp` など）を
使っていれば、Claude はそのコード実行で次を呼べる。

```python
from bl_ext.user_default.meshcheck import check_object
r = check_object(bpy.context.active_object)   # --json と同じ dict（0始まり）＋ r["select"]
bpy.ops.mesh.meshcheck_select(kind="self_intersection")   # 違反箇所を選択
```

`r["select"]` には検査ごとに、選択すべき Blender のポリゴン・辺・頂点の番号が入る。

## ライセンス

GPL-3.0-or-later（`LICENSE`）。Copyright 2026 tacrew。
同梱・依存する Rust クレート（num-bigint、serde_json、pyo3 など）は MIT / Apache-2.0 で、GPLv3 と両立する。

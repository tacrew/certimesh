# meshcheck

[English](README.md) | 日本語

三角形サーフェスメッシュ（OBJ・STL）の妥当性を検査し、判定が正しいことを Lean 4 で証明した検査器。
座標は IEEE-754 double として読み、その正確な値（有理数）で計算する。検査中は一切丸めない。
直すことはせず、どこがなぜ悪いかを漏れなく正確に報告することに特化している。

検査：1. 頂点番号が範囲内で面の中で重複しない　2. 退化面がない　3. どの辺もちょうど2枚の面が共有
4. 向きが一貫している　5. 水密（1〜4 かつ境界辺なし）　6. 自己交差がない（共有する角・辺以外で
面どうしが触れない）　7. 1点で接する頂点がない（頂点の周りの面が1つの扇としてつながる）
8. 面が外を向いている（囲む体積が正。裏返し・厚みゼロを検出）。全体判定は 5〜8 すべて。
意味の細部は `QUESTIONS.ja.md`。

STL はバイナリと ASCII の両方を読む。STL には頂点の共有がないので、座標が完全に一致する角を
1つの頂点にまとめてから検査する（少しでもずれた角はまとめない。その隙間は穴として報告される）。
PLY は ASCII とバイナリ（どちらのバイト順も）を、どのプロパティ型でも読む。バイナリの座標は
そのままの値（float32・float64・整数）、ASCII は OBJ と同じに読む。他のプロパティや要素は読み飛ばす。

四面体メッシュ（CAE 用、Gmsh の `.msh`）も検査できる：T1 節点番号、T2 体積が正、T3 3つ以上の四面体が
共有する面がない、T4 隣り合う四面体が共有面の両側にある、T5 境界面が上の曲面検査1〜8をすべて通る。

```
lake exe meshcheck [--json] model.msh
```

```
cd lean && lake exe cache get && lake build meshcheck
lake exe meshcheck model.obj          # 人が読む形式
lake exe meshcheck --json model.stl   # JSON
lake exe meshcheck --max-pairs 100000 model.obj   # 交わる組は最大10万組まで挙げる
```

`--max-pairs N`（両方の検査器）は交わる組を N 組見つけた時点で探すのをやめ、まだあるかを示す
（JSON の "truncated"）。判定は変わらず、挙げた組が全体の一覧の先頭 N 組であることは証明済み
（`checkCapped_eq`・`checkCapped_ok`）。ワイヤーフレームを重ねたような、交わる組が数億あるメッシュ向け。
Blender 拡張は10万組を使う。

終了コード：0 = OK、1 = NG、2 = 入力エラー。

| ファイル | 内容 |
|---|---|
| `lean/MeshCheck/Spec/` | 仕様（正しいメッシュの定義と、検査器が約束すること） |
| `lean/MeshCheck/Check/` | 実行する検査関数 |
| `lean/MeshCheck/Proofs/` | 正しさの証明（主定理 `check_correct`） |
| `lean/MeshCheck/Parse/` | OBJ・STL・PLY・MSH パーサーと 10進 → double の丸め（信頼部分） |
| `lean/MeshCheck/Main.lean` | CLI |
| `tests/` | テスト用 OBJ・STL・PLY・MSH と期待結果（`expected.json`） |
| `scripts/` | テスト実行、浮動小数点版の比較用チェッカー |
| `PROOF_STATUS.ja.md` / `TRUSTED_BASE.ja.md` / `QUESTIONS.ja.md` / `DEMO.ja.md`（英語版は `.ja` なし） | 証明の状況 / 信頼部分 / 仕様の決定事項 / 浮動小数点版との比較 |

Lean 版の速さ：10万面のトーラスで約1.9秒、10万面の平らな格子で約1.1秒、20万要素の四面体メッシュで
約3.5秒（重い段階は並列に計算する。16スレッドでの値）。

## Rust 版（フェーズ2・3）

`rust/` は同じ検査の高速版（10万面のトーラスで約0.2秒、平らな格子で約0.4秒、20万要素の四面体で約0.6秒）。
**証明はない**。四面体（`.msh`）は CLI だけ対応（C ABI・Python は曲面のみ）。正しさは
`scripts/difftest.py` で Lean 版と突き合わせて確かめる（ランダムな入力と際どい入力で、JSON・
人が読む出力・終了コード・エラーメッセージが完全に一致すること）。
`scripts/metamorphic.py` は両方の検査器に、番号の付け替え・面の並べ替え・平行移動・2の冪倍・
鏡映・面の反転をしたメッシュを与え、答えが対応して変わる（または変わらない）ことを確かめる。

```
cd rust && cargo build --release
target/release/meshcheck-rs [--json] model.obj      # CLI（Lean 版と同じ出力）
```

- C ABI：`rust/capi/include/meshcheck.h`、`libmeshcheck.so` / `libmeshcheck.a`。例は `rust/capi/examples/smoke.c`。
- Python：`cd rust/python && maturin build --release` で wheel（abi3、Python 3.11 以上）。
  `meshcheck.check(vertices, faces, base=0)`（n×3 の numpy 配列はメモリから直接読む。シーケンスも可）、
  `meshcheck.check_obj(path)`・`check_stl`・`check_ply`。結果は `--json` と同じ dict。
- 厳密計算：外積が 0 かどうか、点が平面・直線のどちら側か（orient2d / orient3d）を、浮動小数点の
  フィルタ（Shewchuk の誤差上界）で決まらないときだけ、Shewchuk の適応的な厳密計算（倍精度のまま）で
  正確に計算する。指数が極端な座標は多倍長整数で計算する。自己交差は分離する半空間で素早く否定し、残りを厳密な線形計画で決める。

全部の確認：`scripts/check_all.sh [--large]`（`--large` は10万面のトーラスで時間も測る）。

## Blender アドオン（フェーズ4）

`blender/meshcheck/` は Blender 4.2 以降の拡張機能（extension）。2つの検査器を同梱する。

- **証明済みの検査器（Lean）**：判定を出す。`lake exe meshcheck` と同じプログラム
  （`bin/meshcheck-lean[.exe]`）で、結果が仕様どおりであることが Lean で証明されている。
- **速い検査器（Rust）**：Python wheel。要約・場所・選択に使う。

両方で同じ三角形を検査し、判定と違反の一覧（全8項目と警告）が完全に一致することを毎回確かめる。
食い違えば「CHECKERS DISAGREE」と出し、証明済みの側の判定を採る。パネルでは高速版の結果がすぐ出て、
証明済みの検査器は Blender と並行して動く（その間も Blender は使え、パネルに「proving… N 秒」と止める
ボタンが出る。18万面で約10秒、100万面で約18秒）。終われば証明済みの判定に置き換わる。
パネルの「Proved Checker」や `verify=False` で切れる。スクリプトやフィードバック関数は
`checkers.PROVED_TIME_LIMIT` 秒まで待つ。

```
scripts/build_blender.sh          # blender/dist/ に Linux 用と Windows 用の zip を作る
scripts/build_blender.sh --test   # さらに見つかった全 Blender（ヘッドレス）に入れてテスト
```

- 対応：Linux x64・Windows x64、Blender 4.2 LTS 以降。Blender 4.2.23 と 5.0.1 の Linux 版・Windows 版の
  4通りで `blender/tests/` が通ることを確認済み（Windows 版は WSL から実行）。macOS は未対応。
- Windows 用 wheel は Linux 上で zig を使ってクロスビルドする（`pip install ziglang`、Rust の
  `x86_64-pc-windows-gnu` ターゲット）。Linux 用は manylinux2014（glibc 2.17 以降）。
- Windows 用の Lean のプログラムは `scripts/build_lean_windows.sh`：Linux で Lake が出した C
  （プラットフォームに依存しない）を、Windows 版 Lean ツールチェーン自身の `leanc.exe` で WSL から
  コンパイル・リンクする（ツールチェーンは Windows の一時フォルダに展開するだけ）。全テストファイルで
  Linux 版と出力が1文字も違わないことを確認済み。Lean のプログラムは Mathlib を含まないので
  約4MB、zip は Linux 用 2.0MB・Windows 用 2.5MB。
- インストール：Blender の 編集 › プリファレンス › 拡張機能 › 「ディスクからインストール」で zip を選ぶ。
- 使い方：3D ビューのサイドバー（N）の「Mesh Check」タブ、またはオブジェクトメニューの「Check Mesh」。
  各検査の件数が出て、違反した面・辺・頂点をボタン1つで選択できる（編集モードに入る）。
  その下の「Where」には問題ごと（穴1つ、交差する部品の組1つ、など）の一覧が出て、虫眼鏡のボタンで
  その問題の要素を選択し、3D ビューをその場所に向ける。
- 検査するのは Blender が三角形分割したメッシュ（`loop_triangles`。エクスポート時の三角形化と同じ）。
  座標は Blender が持つ float32 の値そのもの（正確に double に入るので丸めはない）。
  「Apply Modifiers」でモディファイア適用後のメッシュも検査できる。100万三角形で、高速版だけなら約4秒、
  証明済みの検査器も合わせて約25秒。
- 選択は Blender のポリゴン・辺・頂点の番号に戻して行う。四角形の中の対角線のように Blender の辺に
  ない辺は選択できない。

### LLM が Blender でモデリングするとき

LLM が Blender 用の MCP サーバー（`blender-mcp` など、Blender 内で Python を実行できるもの）で
モデリングするとき、形を変えるたびに検査結果をフィードバックとして返せる。

```python
bpy.ops.mesh.meshcheck_feedback()            # アクティブなオブジェクト（結果を print する）
bpy.ops.mesh.meshcheck_feedback(all=True)    # 表示中のすべてのメッシュオブジェクトと、物体どうしの接触・めり込み
```

関数として呼ぶなら、拡張機能のモジュール（名前はインストール元で変わる：公式サイトからなら
`bl_ext.blender_org.meshcheck`）の `feedback()` / `feedback_all()` / `between_objects()`。拡張機能の規約（グローバルな
モジュール辞書に名前を足さない）に従い、短い別名は登録しない。

出力の例：

```
Object "holed" (world coordinates): NG: 1 problem
  verified by the proved checker (Lean); the fast checker agrees
  mesh: 8 vertices, 10 triangles, 1 shell, bounding box (9.0, -1.0, -1.0) to (11.0, 1.0, 1.0), volume undefined (not closed)
  - [check 3] hole or open border 1 of 1: a loop of 4 open edges, length 8.0, around (9.0, 0.0, 0.0), size (0.0, 2.0, 2.0) [Blender vertices 0, 1, 2, 3]
```

- 書き出される形（モディファイア適用後）を検査する。`use_modifiers=False` で元のメッシュ。
- 場所はワールド座標。検査そのものは Blender が持つ座標（ローカル、float32）のまま正確に行う。
- モディファイアがないとき（または `use_modifiers=False`）は、関係する Blender の頂点・辺・ポリゴン番号
  （0始まり）も添える。
- 問題は人が説明するときのまとまりで出す：穴（開いた辺の輪）、溶接されていない継ぎ目（同じ位置の
  重複頂点）、向きが逆の面、交差する部品、1点で接する頂点、裏返った全体、負のスケール。
- 2行目は判定を出した検査器：`verified by the proved checker (Lean); the fast checker agrees`。
- `all=True` では最後に物体どうしを調べる：全物体の三角形をワールド座標で1つのメッシュにまとめて
  検査6にかけ、別の物体の三角形どうしで点を共有するもの（接触もめり込みも）を物体の組ごとに出す。
  他の物体の箱と重ならない三角形は最初から除く。物体の組ごとに、めり込んでいる（表面が交差する、または同じ向きの面が
  同一平面で重なる）か、閉じた物体の中に他方が入っている（表面が接していなくても検出する）か、
  接しているだけかも出す。どの表面が交わるかは証明済みの検査器が確かめ、この3分類は拡張が正確な
  有理数の符号で計算する（こちらは証明していない）。組の一覧も証明済みの検査器の結果で、速い検査器と
  一致を確かめる。部品を組み合わせる形では接触は普通なので NG にはせず、情報として出す：

  ```
  Between objects (world coordinates): 1 pair of objects: 1 overlap (their surfaces cross) (fine for parts meant to touch or be joined; ...)
    verified by the proved checker (Lean); the fast checker agrees
    - "Seat" and "Leg.001" overlap (surfaces cross): 8 triangle pairs, around (0.4, 0.4, 0.45) [Blender polygons 2, 5 of "Seat"; polygons 0, 1 of "Leg.001"]
  ```
- 何も変更しない（検出だけ）。

エージェントへの指示（CLAUDE.md やシステムプロンプト）に入れる文例：

```
When you build or change meshes in Blender, check them after every change by running
    bpy.ops.mesh.meshcheck_feedback(all=True)
in Blender (it prints its report). It checks the objects as exported (modifiers applied),
with exact arithmetic and a checker whose results are proved correct, and reports each
problem with its location in world coordinates and the Blender element indices. Treat any
NG as a bug in your model and resolve it before continuing. The last section lists the
objects that touch, overlap or sit inside one another: fine for parts meant to be
joined, a bug for objects meant to stay apart.
```

詳しい結果が要るとき：`check_object(obj)` は `--json` と同じ dict（0始まり）に、`r["select"]`
（検査ごとに選択すべき Blender の要素番号）、`r["summary"]`（上の要約の JSON）、`r["proved"]`
（証明済みの検査器の判定 `{"ok", "agrees"}`）を加えたものを返す。
`bpy.ops.mesh.meshcheck_select(kind="self_intersection")` で違反箇所を選択できる。

ファイル（OBJ・STL）に対しては CLI の `meshcheck-rs --summary model.stl` が同じ要約を出す
（`--json` と組み合わせると JSON）。

## ライセンス

GPL-3.0-or-later（`LICENSE`）。Copyright 2026 tacrew。
同梱・依存する Rust クレート（num-bigint、robust、serde_json、pyo3 など）は MIT / Apache-2.0 で、GPLv3 と両立する。

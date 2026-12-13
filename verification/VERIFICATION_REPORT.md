# ConvexGaussianLean Version 0.1 検証報告

Ubuntu 24.04(x86_64)で、Lean 4.37.0-rc1(`0b77e12952ad39077d80d8bd6b66d601f225c321`)と Mathlib v4.37.0-rc1(`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`)を使用した。Lean は `lean-toolchain`、Mathlib は `lakefile.toml` と `lake-manifest.json` で固定した。

| 項目 | 最終検証結果 |
| --- | --- |
| 統合ソースの作成 | 元の開発版でルート `ConvexGaussianLean.lean` の import 閉包にある証明モジュール 271 件(凍結 11 ファイルを除く)を、依存順に `ConvexGaussian.lean` へ連結した。各モジュールは `section` と `end` で囲み、元のファイル末で閉じていなかった `noncomputable section` などのスコープを閉じた。定義・定理の式と証明スクリプトの変更は、次の行の名前空間の補完だけである。 |
| 名前空間の補完 | 1ファイルにすると、元は import していなかった親名前空間の定義(凍結ファイルの `ConvexGaussianLean.support` など)が見え、`open` で参照していた識別子がそちらに解決される。元のモジュール版を Lean で再展開して識別子 99,859 箇所の解決先を記録し、統合後に解決先が変わる 56 モジュールの 1,051 箇所に名前空間を補った(41 種類、下表)。 |
| 宣言の照合 | 元のモジュール版と統合版の環境を Lean で読み出して比較した。利用者レベルの宣言 4,615 件(定理 4,009、定義 600、帰納型・構成子・再帰子 各 2)が両方にあり、型はすべて一致し、定義 600 件の本体もすべて一致した。比較では非公開名を利用者名に正規化し、定理への参照はその命題で同一視した(証明の無関係性)。違いは、モジュール名を内部名に含む局所記法の構文定義、番号付きの補助補題と補助 matcher、モジュール名から自動生成される局所インスタンス名 1 件に限られる。凍結 11 ファイルの宣言は完全に一致した。 |
| `lake build` | 既定ターゲットの `ConvexGaussianLean` と `ConvexGaussian` が成功(エラー 0、統合ファイルの展開は約 220 秒、ピークメモリ約 8.9 GB)。元のモジュール版も同じ環境でビルドに成功した(406 秒)。 |
| `bash scripts/audit_axioms.sh` | 統合ファイル全体を再検証。非公開・生成宣言を含む 6,659 件と公開ライブラリの 258 件が推移的公理監査に合格。主要宣言 21 件の公理出力も確認した。[公理監査](AXIOM_AUDIT.md) |
| 保護命題 | `ConvexGaussianLean/Definitions.lean`、`Definitions/` の 4 件、`Statement.lean`、`Statements/` の 5 件は元の開発版とバイト一致し、開発版の静的監査に記録された SHA-256 とも一致した。`completionContract` が元の `Spec.CompletionContract` 型を、`theorem_1_1` が元の `Spec.Theorem_1_1` 型を持つことを Lean で検証した。 |
| 論文との対応 | 番号付き結果 16 件(定理 1.1、命題 1.2、系 1.3、補題 2.1–5.4、命題 4.2–7.1)と補助目標 53 件を、保護命題と Lean の定理名で対応付けた。[対応表](PROOF_MAPPING.md) |
| PDF | 開発版に PDF はなかったため、TeX 原稿(開発版とバイト一致)から pdfLaTeX(TeX Live 2023/Debian、pdfTeX 1.40.25)で 2 パスのコンパイルにより生成した。11 ページ。未定義参照の警告はなく、microtype のフォント拡張に関する pdfTeX の警告 2 件が残る。 |
| GitHub Actions | push、pull request、手動起動でビルドと監査を実行する。GitHub ホスト上での実行は公開前のため未確認。 |

## 名前空間を補った識別子

| 元の識別子 | 補完後 | 箇所 | モジュール |
| --- | --- | --- | --- |
| `SignedLabel` | `B027.SignedLabel` | 141 | B028, B029b, B030, B030Statement, B031, B032, B033a, B033b, B033c, B034a |
| `signedVector` | `B027.signedVector` | 140 | B028, B029b, B030, B030Statement, B031, B032, B033a, B033b, B033c, B034a |
| `W` | `B030.W` | 81 | B031, B032, B033a, B033b, B033c |
| `support` | `B066a.support` | 75 | B066b, B066c, B067b, B067c, B068a, B068b |
| `parallelBody` | `B060b.parallelBody` | 56 | B062, B063a, B063b, B063c, B064b, B065a, B065b, B068b |
| `mu` | `B030.mu` | 44 | B031, B032, B033b, B033c |
| `w` | `B030.w` | 43 | B031, B032, B033b, B033c |
| `kappa` | `B063c.kappa` | 37 | B064a, B064b, B068b |
| `Omega` | `B030.Omega` | 33 | B031, B032, B033b, B033c |
| `diffSpan` | `B030.diffSpan` | 33 | B031, B033a, B033b, B034a |
| `c` | `B030.c` | 31 | B031, B032, B033b |
| `signedVector` | `B046.signedVector` | 29 | B047b |
| `gauge` | `_root_.gauge` | 26 | B021, B021Statement, B022Statement, B023Statement, B024aStatement, B024bStatement, B024cStatement |
| `levelQ` | `B056a.levelQ` | 24 | B056c, B057, B058 |
| `sphereGrad` | `B050a.sphereGrad` | 24 | B050b, B051a, B066b, B066c, B067c |
| `winnerCone` | `B045a.winnerCone` | 24 | B045b, B046, B047b |
| `levelI` | `B056a.levelI` | 23 | B056c, B057, B058 |
| `fdk` | `B048.fdk` | 21 | B049, B053 |
| `levelV` | `B056a.levelV` | 16 | B056c, B057, B058 |
| `intrinsicVolume` | `B063c.intrinsicVolume` | 14 | B064b, B068b |
| `faceFlux` | `B052a.faceFlux` | 13 | B052c, B053, B056c |
| `support_lipschitz` | `B066a.support_lipschitz` | 12 | B066c, B067c, B068a, B068b, B070, B071a, B072a, B072b, B073b |
| `blockMap` | `B036.blockMap` | 11 | B037a, B037b |
| `support` | `B059a.support` | 11 | B059b |
| `AGP` | `B027.AGP` | 10 | B028, B029b, B033b |
| `SignedSet` | `B027.SignedSet` | 9 | B028, B029b, B030, B033b, B033c |
| `positiveVertices` | `B076a.positiveVertices` | 8 | B076b |
| `simplex` | `B030.simplex` | 8 | B031, B034a |
| `body_nonempty` | `B069.body_nonempty` | 7 | B070, B073a, B073b |
| `sphereDiv` | `B050b.sphereDiv` | 7 | B051b |
| `body_convex` | `B069.body_convex` | 6 | B070, B073a, B073b, B075 |
| `faceNormal` | `B060b.faceNormal` | 6 | B061a |
| `kernel` | `B048.kernel` | 6 | B049, B053 |
| `gaussianField` | `B046.gaussianField` | 5 | B047b |
| `kappa_zero` | `B063c.kappa_zero` | 4 | B064a, B064b, B071a |
| `area` | `B030.area` | 3 | B031, B034a |
| `disk_subset_body` | `B069.disk_subset_body` | 3 | B075 |
| `kappa_pos` | `B063c.kappa_pos` | 3 | B064a, B068b |
| `body_subset_ball` | `B073b.body_subset_ball` | 2 | B074a |
| `nearest_exists` | `B060b.nearest_exists` | 1 | B073b |
| `qdk` | `B049.qdk` | 1 | B053 |

`_root_.gauge` は Mathlib の `gauge` を指す。元の版では凍結定義の `ConvexGaussianLean.gauge` を import していないモジュールで使われていた。

## 開発版から配布物に含めなかったもの

開発記録の `docs/`、`reports/`(ビルドログ)、`provenance/`、`tools/`、`Archive/`(ルートから import されない試行候補)、ルートから到達しない Statement モジュール 15 件(`B016bStatement`、`B017Statement`、`B019Statement`、`B020Statement`、`B025Statement`、`B027Statement`–`B029bStatement`、`B031Statement`–`B034aStatement`)、テンプレート由来のワークフロー `create-release.yml` と `update.yml`。これらは主定理の証明に使われていない。

Lean のリンターや非推奨 API に関する警告は残る。再現手順は [README.md](../README.md)、配布ファイルの SHA-256 は [SHA256SUMS.txt](../SHA256SUMS.txt) を参照。

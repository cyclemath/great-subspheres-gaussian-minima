# ConvexGaussianLean Version 0.1 推移的公理監査

許容公理は `propext`、`Classical.choice`、`Quot.sound`。再現コマンドは `lake build` と `bash scripts/audit_axioms.sh`。

- 統合ソースの `#print axioms` は主要宣言 21 件の推移的公理を報告した。すべて許容集合内だった。
- 全宣言監査では、統合ファイルの一時コピーに監査コマンドを追記し、Lean の `collectAxioms` をローカル宣言全 6,659 件に適用した。非公開・生成宣言も含め、すべて許容集合内だった。
- 公開ライブラリは 10 モジュール 258 件を検査した。内訳は `ConvexGaussianLean.Definitions.Core` 30 件、`Definitions.Measure` 34 件、`Definitions.Active` 43 件、`Definitions.Geometry` 46 件、`Statements.Core` 23 件、`Statements.Intrinsic` 10 件、`Statements.Active` 25 件、`Statements.Reduction` 26 件、`Statements.Comparison` 16 件、`Statement` 5 件。`ConvexGaussianLean.Definitions` は import だけのファイルで、宣言を持たない。
- `sorryAx` と独自の未証明公理への推移的依存は 0 件。公開 Lean ソースに `sorry`、`admit`、独自の `axiom` 宣言、`opaque`、`native_decide`、`implemented_by`、`extern`、`unsafe` も検出しなかった。
- 一時コピーの末尾で `ConvexGaussianLean.CompletionBinding.completionContract` を元の `ConvexGaussianLean.Spec.CompletionContract` 型に、`ConvexGaussianLean.Theorem11Binding.theorem_1_1` を元の `ConvexGaussianLean.Spec.Theorem_1_1` 型に対して再検査した。
- 監査スクリプトは `lakefile.toml` の `maxSynthPendingDepth = 3` と `relaxedAutoImplicit = false` を `lake env lean` に渡す。前者がないと一部の証明の型クラス推論が通らない。

主な `#print axioms` の出力は次のとおり。

```text
'ConvexGaussianLean.Theorem11Binding.mainIdentityCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Theorem11Binding.mainIdentity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Theorem11Binding.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B070Binding.proposition_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.ComparisonBinding.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B018.lemma_2_1_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B068bBinding.lemma_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Lemma32Binding.lemma_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B024Binding.lemma_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B040Binding.proposition_4_2_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B078c.frozen_proposition_5_1_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B049Binding.lemma_5_2_frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Lemma53Stokes.lemma_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Lemma54Binding.lemma_5_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Prop61Binding.proposition_6_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.RankBinding.proposition_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.Prop63Binding.proposition_6_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.B078c.c63_proposition_7_1_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.CompletionBinding.paperResults' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.CompletionBinding.supplementaryResults' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConvexGaussianLean.CompletionBinding.completionContract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

対象ファイルのハッシュは [SHA256SUMS.txt](../SHA256SUMS.txt)、検証環境と他の結果は [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) を参照。

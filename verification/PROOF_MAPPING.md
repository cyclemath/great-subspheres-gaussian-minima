# Version 0.1 manuscript and Lean correspondence

The canonical manuscript is [convex_hulls_great_subspheres_gaussian_minima.tex](../paper/convex_hulls_great_subspheres_gaussian_minima.tex). Section and theorem numbers below also apply to the [compiled PDF](../paper/convex_hulls_great_subspheres_gaussian_minima.pdf). Lean theorem names in the tables are in the `ConvexGaussianLean` namespace of [ConvexGaussian.lean](../ConvexGaussian.lean). Every protected target is a `Prop` in the `ConvexGaussianLean.Spec` namespace of the protected library: the definitions are in [ConvexGaussianLean/Definitions](../ConvexGaussianLean/Definitions) and the statements in [ConvexGaussianLean/Statements](../ConvexGaussianLean/Statements) and [ConvexGaussianLean/Statement.lean](../ConvexGaussianLean/Statement.lean).

`CompletionBinding.completionContract : Spec.CompletionContract` proves `Spec.PaperResults ∧ Spec.SupplementaryResults`. `CompletionBinding.paperResults` and `CompletionBinding.supplementaryResults` assemble the conjuncts from the theorems listed below.

## Numbered results

| Manuscript | Protected target | Lean theorem |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`), volume–Gaussian identity | `Theorem_1_1` | `Theorem11Binding.theorem_1_1` |
| Proposition 1.2 (`prop:V2`), second intrinsic volume | `Proposition_1_2` | `B070Binding.proposition_1_2` |
| Corollary 1.3 (`cor:kunisky`), conditional sharp volume bound | `Corollary_1_3` | `ComparisonBinding.corollary_1_3` |
| Lemma 2.1 (`lem:dimension`), dimension and repeated lines | `Lemma_2_1` | `B018.lemma_2_1_candidate` |
| Lemma 2.2 (`lem:V2-support`), support-function quadratic formula | `Lemma_2_2` | `B068bBinding.lemma_2_2` |
| Lemma 3.2 (`lem:cell-geometry`), geometry required by integration | `Lemma_3_2` | `Lemma32Binding.lemma_3_2` |
| Lemma 4.1 (`lem:duality`), conjugacy and level matching | `Lemma_4_1` | `B024Binding.lemma_4_1` |
| Proposition 4.2 (`prop:active-volume`), active-stratum volume | `Proposition_4_2` | `B040Binding.proposition_4_2_candidate` |
| Proposition 5.1 (`prop:gaussian-flux`), Gaussian pair flux | `Proposition_5_1` | `B078c.frozen_proposition_5_1_candidate` |
| Lemma 5.2 (`lem:q-positive`), scalar remainders | `Lemma_5_2` | `B049Binding.lemma_5_2_frozen` |
| Lemma 5.3 (`lem:cell-divergence`), cell divergence and the zero boundary | `Lemma_5_3` | `Lemma53Stokes.lemma_5_3` |
| Lemma 5.4 (`lem:simplex-flux`), oriented simplex face flux | `Lemma_5_4` | `Lemma54Binding.lemma_5_4` |
| Proposition 6.1 (`prop:continuity`), continuous extension | `Proposition_6_1` | `Prop61Binding.proposition_6_1` |
| Proposition 6.2 (`prop:rank-reduction`), reduction to the span of the normals | `Proposition_6_2` | `RankBinding.proposition_6_2` |
| Proposition 6.3 (`prop:rank-two`), rank at most two | `Proposition_6_3` | `Prop63Binding.proposition_6_3` |
| Proposition 7.1 (`prop:polygon`), active-polygon formula without general position | `Proposition_7_1` | `B078c.c63_proposition_7_1_candidate` |

`Spec.Theorem_1_1` is the conjunction of `MainIdentityCoordinates`, of `MainIdentity`, `Proposition_6_1`, `GenericCorrection` and `Proposition_6_3` for every coordinate space `Ambient d`, and of `Proposition_7_1`. The first two conjuncts are proved by `Theorem11Binding.mainIdentityCoordinates` and `Theorem11Binding.mainIdentity`. Definition 3.1 (`def:agp`) is the protected definition `AGP`. Remarks 2.3, 5.5 and 7.2 state no separate theorem. The tetrahedron check of Remark 7.2 is the supplementary target `TetrahedronCheck`.

## Supplementary targets

These are the source identities, normalizations and representation bridges that the proof uses. They are goals of `Spec.SupplementaryResults`, never hypotheses of `Spec.PaperResults`.

| Protected target | Lean theorem |
| --- | --- |
| `AmbientDimensions` | `ambientDimensions` |
| `GramCorrespondence` | `gramCorrespondence` |
| `GramFactorCorrect` | `gramFactorCorrect` |
| `GaussianGramLaw` | `B078c.frozen_gaussianGramLaw_candidate` |
| `BodyBasics` | `bodyBasics` |
| `MinAttained` | `minAttained` |
| `SupportIdentity` | `supportIdentity` |
| `PolarIdentity` | `polarIdentity` |
| `Normalization` | `normalization` |
| `GaussianProjectionCovariance` | `gaussianProjectionCovariance` |
| `RadialMoment` | `B017Binding.radialMoment` |
| `RadiusAngleLaw` | `B017Binding.radiusAngleLaw` |
| `MinNoAtoms` | `B018.minNoAtoms_candidate` |
| `DedupInvariance` | `dedupInvariance` |
| `DedupExistence` | `dedupExistence` |
| `UniqueIndexAE` | `B069Binding.uniqueIndexAE` |
| `RankOneGauge` | `B025Binding.rankOneGauge` |
| `Steiner` | `SteinerBinding.steiner` |
| `SupportGradientAE` | `B066aBinding.supportGradientAE` |
| `ActiveGradientSquare` | `B069GradBinding.activeGradientSquare` |
| `WeakGradientBridge` | `WeakGradientBinding.weakGradientBridge` |
| `PlanarSupportArea` | `B071aBinding.planarSupportArea` |
| `KubotaTwo` | `KubotaBinding.kubotaTwo` |
| `CellParameterFacts` | `B031Binding.cellParameterFacts` |
| `CellBoundaryTransversality` | `B033aBinding.cellBoundaryTransversality` |
| `ActiveSubgradient` | `B035.activeSubgradient_candidate` |
| `BlockMapComponents` | `B036Binding.b036_contract_candidate` |
| `StratumCoverage` | `B039bBinding.stratumCoverage_candidate` |
| `GaussianFieldDivergence` | `B046Binding.frozen_gaussian_field_divergence_candidate` |
| `WinnerConesAE` | `B041aBinding.frozen_winner_cones_ae_candidate` |
| `ZeroBoundaryLimit` | `ZeroBoundaryBinding.zeroBoundaryLimit` |
| `Recurrence` | `RecurrenceBinding.recurrence` |
| `GenericCorrection` | `GenericCorrectionBinding.genericCorrection` |
| `RankFiberIntegral` | `RankBinding.rankFiberIntegral` |
| `ZoneSupport` | `ZoneSupportBinding.zoneSupport` |
| `ZoneIntegral` | `ZoneIntegralBinding.zoneIntegral` |
| `AGPOpenDense` | `B029bBinding.agpOpenDense` |
| `ScalarDerivative` | `B049Binding.scalarDerivative_frozen` |
| `GaussianInterfaceRadial` | `B047aBinding.frozen_gaussian_interface_radial_candidate` |
| `Q33` | `Q33Binding.q33` |
| `TriangleParameters` | `TriangleBinding.triangleParameters` |
| `SignedTripleFormula` | `SignedTripleBinding.signedTripleFormula` |
| `PolygonDedup` | `B078c.c63_polygonDedup_candidate` |
| `PolygonVolumeFlux` | `B078c.c60_polygonVolumeFlux_candidate` |
| `PolygonEdgeIncidence` | `B078c.c63_polygonEdgeIncidence_candidate` |
| `TetrahedronCheck` | `TetraBinding.tetrahedronCheck` |
| `SquareTripleOvercount` | `SquareTriple.squareTripleOvercount` |
| `CosineGramRank` | `CosineGramBinding.cosineGramRank` |
| `CosineMomentLaw` | `CosineMomentBinding.cosineMomentLaw` |
| `CosineVolume` | `CosineVolumeBinding.cosineVolume` |
| `RadialCDF` | `RadialCDFBinding.radialCDF` |
| `ConjectureImplications` | `ImplicationsBinding.conjectureImplications` |
| `CorrectedComparison` | `ComparisonBinding.correctedComparison` |

The `_candidate` suffix in some names is inherited from the development history. It does not mark an unproved statement: the axiom audit covers these theorems like all others.

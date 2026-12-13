import ConvexGaussianLean.Statements.Core
import ConvexGaussianLean.Statements.Intrinsic
import ConvexGaussianLean.Statements.Active
import ConvexGaussianLean.Statements.Reduction
import ConvexGaussianLean.Statements.Comparison

namespace ConvexGaussianLean.Spec

/-- Public completion contract for the numbered results. Not asserted or proved. -/
def PaperResults : Prop :=
  Theorem_1_1 ∧ (∀ d : ℕ, Proposition_1_2 (Ambient d)) ∧ Corollary_1_3 ∧
  (∀ d : ℕ, Lemma_2_1 (Ambient d) ∧ Lemma_2_2 (Ambient d) ∧ Lemma_3_2 (Ambient d) ∧
    Lemma_4_1 (Ambient d) ∧ Proposition_4_2 (Ambient d) ∧ Proposition_5_1 (Ambient d) ∧
    Lemma_5_3 (Ambient d) ∧ Lemma_5_4 (Ambient d) ∧ Proposition_6_1 (Ambient d) ∧
    Proposition_6_2 (Ambient d) ∧ Proposition_6_3 (Ambient d)) ∧
  Lemma_5_2 ∧ Proposition_7_1

/-- Additional source identities, normalizations and representation bridges.
    These are also goals, never hypotheses of PaperResults. -/
def SupplementaryResults : Prop :=
  AmbientDimensions ∧ GramCorrespondence ∧ GramFactorCorrect ∧ GaussianGramLaw ∧
  (∀ d : ℕ, BodyBasics (Ambient d) ∧ MinAttained (Ambient d) ∧ SupportIdentity (Ambient d) ∧
    PolarIdentity (Ambient d) ∧ Normalization (Ambient d) ∧ GaussianProjectionCovariance (Ambient d) ∧ RadialMoment (Ambient d) ∧
    RadiusAngleLaw (Ambient d) ∧ MinNoAtoms (Ambient d) ∧ DedupInvariance (Ambient d) ∧
    DedupExistence (Ambient d) ∧ UniqueIndexAE (Ambient d) ∧ RankOneGauge (Ambient d) ∧
    Steiner (Ambient d) ∧ SupportGradientAE (Ambient d) ∧ ActiveGradientSquare (Ambient d) ∧
    WeakGradientBridge (Ambient d) ∧ PlanarSupportArea (Ambient d) ∧ KubotaTwo (Ambient d) ∧
    CellParameterFacts (Ambient d) ∧ CellBoundaryTransversality (Ambient d) ∧ ActiveSubgradient (Ambient d) ∧
    BlockMapComponents (Ambient d) ∧ StratumCoverage (Ambient d) ∧ GaussianFieldDivergence (Ambient d) ∧
    WinnerConesAE (Ambient d) ∧ ZeroBoundaryLimit (Ambient d) ∧ Recurrence (Ambient d) ∧
    GenericCorrection (Ambient d) ∧ RankFiberIntegral (Ambient d) ∧ ZoneSupport (Ambient d) ∧ ZoneIntegral (Ambient d)) ∧
  (∀ d n : ℕ, AGPOpenDense d n) ∧ ScalarDerivative ∧ GaussianInterfaceRadial ∧ Q33 ∧
  TriangleParameters ∧ SignedTripleFormula ∧ PolygonDedup ∧ PolygonVolumeFlux ∧ PolygonEdgeIncidence ∧
  TetrahedronCheck ∧ SquareTripleOvercount ∧ CosineGramRank ∧ CosineMomentLaw ∧ CosineVolume ∧
  RadialCDF ∧ ConjectureImplications ∧ CorrectedComparison

def CompletionContract : Prop := PaperResults ∧ SupplementaryResults

end ConvexGaussianLean.Spec

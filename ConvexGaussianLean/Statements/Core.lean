import ConvexGaussianLean.Definitions

/-! Specification propositions. A definition of a Prop is not a proof of that Prop. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean
namespace Spec
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def AmbientDimensions : Prop := ∀ d : ℕ, dim (Ambient d) = d

def MinAttained (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, ∀ x : E,
    (∃ i : Fin n, minProjection v x = |ip x (v i)|) ∧
    (∀ i, minProjection v x ≤ |ip x (v i)|) ∧ 0 ≤ minProjection v x

/-- All top-level quantified configuration results use an indexed nonempty unit list. -/
def BodyBasics (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
  (body v).Nonempty ∧ IsCompact (body v) ∧ Convex ℝ (body v) ∧ symmetric (body v) ∧
  body v ⊆ ball E ∧ (2 ≤ dim E → body v = sphereHull v)

def SupportIdentity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → ∀ x : E,
  support (body v) x ^ 2 = ‖x‖ ^ 2 - minProjection v x ^ 2 ∧
  support (body v) x ^ 2 = sSup (Set.range fun i => ‖unitHyperplaneProjection (v i) x‖ ^ 2) ∧
  support (body v) x = sSup (wedge x '' normalHull v) ∧
  (‖x‖ = 1 → support (body v) x ^ 2 = 1 - minProjection v x ^ 2)

def PolarIdentity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
  polar (body v) = {x | ∀ i, ‖unitHyperplaneProjection (v i) x‖ ≤ 1} ∧
  polar (body v) = sinePolar (normalHull v)

def GramCorrespondence : Prop :=
  (∀ d n : ℕ, 0 < n → ∀ v : UnitConfig (Ambient d) n, unitNormals v →
    correlation (gram v) ∧ (gram v).rank = dim (normalSpan v)) ∧
  (∀ d n : ℕ, 0 < n → ∀ S : Matrix (Fin n) (Fin n) ℝ,
    correlation S → S.rank ≤ d → ∃ v : UnitConfig (Ambient d) n, unitNormals v ∧ gram v = S)

def GaussianGramLaw : Prop :=
  ∀ d n : ℕ, 0 < n → ∀ v : UnitConfig (Ambient d) n, unitNormals v →
    jointProjectionLaw v = correlationLaw (gram v) ∧
    minLaw v = correlationMinLaw (gram v) ∧ moment v = correlationMoment (gram v)

def GaussianProjectionCovariance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  (∀ a : E, Measure.map (fun x : E => ip x a) (stdLaw E) = scalarGaussianLaw ‖a‖ ∧
    (∫ x : E, ip x a ∂(stdLaw E)) = 0) ∧
  (∀ a b : E, Integrable (fun x : E => ip x a * ip x b) (stdLaw E) ∧
    (∫ x : E, ip x a * ip x b ∂(stdLaw E)) = ip a b)

def GramFactorCorrect : Prop := ∀ n : ℕ, 0 < n → ∀ S : Matrix (Fin n) (Fin n) ℝ,
  correlation S → gram (gramFactor S) = S ∧ unitNormals (gramFactor S)

def Normalization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  0 < kappa (dim E) ∧ vol (ball E) = kappa (dim E) ∧ kappa 0 = 1 ∧
  (stdLaw E) Set.univ = 1 ∧ Integrable (fun x : E => ‖x‖ ^ 2) (stdLaw E) ∧
  (∫ x : E, ‖x‖ ^ 2 ∂(stdLaw E)) = (dim E : ℝ) ∧
  (0 < dim E → (sphereMeasure E) (sphere E) = ENNReal.ofReal ((dim E : ℝ) * kappa (dim E)) ∧
    (sphereMeasure E) (sphere E)ᶜ = 0 ∧ (normalizedSphere E) Set.univ = 1) ∧
  (dim E = 1 → ∀ u : E, ‖u‖ = 1 → (sphereMeasure E) {u} = 1)

def RadialMoment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  0 < dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    Integrable (fun x => minProjection v x ^ 2) (stdLaw E) ∧
    moment v = (∫ u : E, minProjection v u ^ 2 ∂(sphereMeasure E)) / kappa (dim E)

def RadiusAngleLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  0 < dim E → Measure.map (fun x : E => (‖x‖, radialDirection x)) (stdLaw E) =
    (Measure.map (fun x : E => ‖x‖) (stdLaw E)).prod (normalizedSphere E)

def MinNoAtoms (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → ∀ t : ℝ, minLaw v {t} = 0

def Lemma_2_1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    ((interior (body v)).Nonempty ↔ ∃ i j, ¬ sameLine (v i) (v j)) ∧
    ((interior (body v)).Nonempty ↔ 2 ≤ (gram v).rank) ∧
    ((gram v).rank = 1 → (∀ i, body v = disk (v i)) ∧ vol (body v) = 0 ∧ moment v = 1)

def DedupInvariance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ (v : UnitConfig E n) (v' : UnitConfig E m),
    unitNormals v → unitNormals v' → sameLineFamily v v' →
    body v = body v' ∧ minProjection v = minProjection v' ∧ correction v = correction v'

def DedupExistence (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ v' : UnitConfig E m,
      unitNormals v' ∧ distinctLines v' ∧ sameLineFamily v v'

def UniqueIndexAE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    ((∀ᵐ u ∂(sphereMeasure E), ∃! i : Fin n, |ip u (v i)| = minProjection v u) ↔ distinctLines v)

def Lemma_4_1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → symmetric K → (interior K).Nonempty →
    (∀ y, gauge K y ≠ ⊤ ∧ conjugate (phi K) y = (((gauge K y).toReal ^ 2 / 2 : ℝ) : EReal)) ∧
    (∀ x y, y ∈ subgradient (phi K) x → (gauge K y).toReal = support K x) ∧
    subgradientImage (phi K) (polar K) = K ∧
    (∀ᵐ y ∂(volume : Measure E), ∀ x x', y ∈ subgradient (phi K) x → y ∈ subgradient (phi K) x' → x = x')

def RankOneGauge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ a : E, ‖a‖ = 1 → ∀ y : E,
    (ip y a = 0 → gauge (disk a) y = ENNReal.ofReal ‖y‖ ∧ conjugate (phi (disk a)) y = ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) ∧
    (ip y a ≠ 0 → gauge (disk a) y = ⊤ ∧ conjugate (phi (disk a)) y = ⊤)

end Spec
end ConvexGaussianLean

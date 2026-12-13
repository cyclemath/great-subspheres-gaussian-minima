import ConvexGaussianLean.Statements.Reduction

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean

namespace Spec

def CosineGramRank : Prop := ∀ d n : ℕ, 2 ≤ d → 0 < n →
  unitNormals (cosineNormals d n) ∧
  (∀ i j : Fin n, gram (cosineNormals d n) i j = Real.cos (Real.pi * ((i.val : ℝ) - j.val) / n)) ∧
  (gram (cosineNormals d n)).rank = min 2 n

def CosineMomentLaw : Prop := ∀ d n : ℕ, 2 ≤ d → 0 < n →
  minLaw (cosineNormals d n) = cosineModelLaw n ∧
  moment (cosineNormals d n) = (4 * (n : ℝ) / Real.pi) *
    (∫ θ in 0..(Real.pi / (2 * n)), Real.sin θ ^ 2) ∧
  moment (cosineNormals d n) = cn n

def CosineVolume : Prop := ∀ d n : ℕ, 2 ≤ d → 0 < n →
  vol (body (cosineNormals d n)) = volumeBound d n

def ZoneSupport (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / 2 →
    zoneUnion v α = {u | ‖u‖ = 1 ∧ minProjection v u ≤ Real.sin α} ∧
    zoneUnion v α = {u | ‖u‖ = 1 ∧ Real.cos α ≤ support (body v) u}

def ZoneIntegral (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    moment v = 2 * (dim E : ℝ) * (∫ s in 0..1, s * (1 - zoneMass v (Real.arcsin s)))

def RadialCDF : Prop := ∀ d n : ℕ, 2 ≤ d → 0 < n → ∀ v : UnitConfig (Ambient d) n, unitNormals v →
  ∀ t : ℝ, 0 ≤ t → cdf (minLaw v) t = ∫ ρ, zoneMass v (radialThreshold t ρ) ∂(radiusLaw d)

def ConjectureImplications : Prop := ∀ d n : ℕ, 2 ≤ d → 0 < n →
  (zoneComparison d n → stochasticComparison d n) ∧
  (stochasticComparison d n → momentComparison d n) ∧
  (3 ≤ d → momentComparison d n → ∀ v : UnitConfig (Ambient d) n, unitNormals v → vol (body v) ≤ volumeBound d n)

def CorrectedComparison : Prop := ∀ d n : ℕ, 3 ≤ d → 0 < n → ∀ v : UnitConfig (Ambient d) n, unitNormals v →
  (vol (body v) ≤ volumeBound d n ↔ cn n ≤ moment v + correction v / kappa d) ∧
  (cn n ≤ moment v → vol (body v) ≤ volumeBound d n) ∧
  (cn n ≤ moment v → (vol (body v) = volumeBound d n ↔ moment v = cn n ∧ correction v = 0))

def Corollary_1_3 : Prop := ∀ d n : ℕ, 3 ≤ d → 0 < n →
  (momentComparison d n → ∀ v : UnitConfig (Ambient d) n, unitNormals v → vol (body v) ≤ volumeBound d n) ∧
  unitNormals (cosineNormals d n) ∧ vol (body (cosineNormals d n)) = volumeBound d n ∧
  (n = 1 → volumeBound d n = 0 ∧ ∀ v : UnitConfig (Ambient d) n, unitNormals v → vol (body v) = 0)

def MainIdentity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    vol (body v) = kappa (dim E) * (1 - moment v) - correction v ∧ 0 ≤ correction v

def MainIdentityCoordinates : Prop := ∀ d n : ℕ, 3 ≤ d → 0 < n →
  ∀ v : UnitConfig (Ambient d) n, unitNormals v →
    vol (body v) = kappa d * (1 - moment v) - correction v ∧ 0 ≤ correction v

/-- Frozen public mathematical target, including the four substantive clauses of Thm 1.1.
    This definition is not a theorem proving any of those clauses. -/
def Theorem_1_1 : Prop :=
  MainIdentityCoordinates ∧ (∀ d : ℕ, MainIdentity (Ambient d) ∧ Proposition_6_1 (Ambient d) ∧
    GenericCorrection (Ambient d) ∧ Proposition_6_3 (Ambient d)) ∧ Proposition_7_1

end Spec
end ConvexGaussianLean

import ConvexGaussianLean.Statements.Core

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean.Spec

def AGPOpenDense (d n : ℕ) : Prop :=
  2 ≤ d → 0 < n →
    IsOpen {v : {v : UnitConfig (Ambient d) n // unitNormals v} | AGP v.val} ∧
    Dense {v : {v : UnitConfig (Ambient d) n // unitNormals v} | AGP v.val}

def Lemma_3_2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    (∀ θ : E, ‖θ‖ = 1 → 0 < minProjection v θ → (positiveActiveLabels v θ).card ≤ dim E) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ dim E → ∀ τ ∈ activeSets v k,
      dim (diffSpan v τ) = k - 1 ∧ dim (W v τ) = dim E - k + 1 ∧
      0 < area v τ ∧ 0 < c v τ ∧ c v τ < 1 ∧
      IsOpen {θ : ↥(sphere (W v τ)) | ((θ.val : W v τ) : E) ∈ Omega v τ} ∧
      (∀ θ ∈ closure (Omega v τ), 0 ≤ mu v τ θ ∧ mu v τ θ ≤ c v τ) ∧
      Omega v τ = ⋃ s : Fin n → Bool, signedCell v τ s ∧
      (∀ θ ∈ closure (Omega v τ), 0 < mu v τ θ → ∃ η : SignedSet n,
        τ ⊆ η ∧ η = positiveActiveLabels v θ ∧ η ∈ activeSets v η.card ∧
        dim (W v τ) - dim (W v η) = η.card - k) ∧
      (k = dim E → Omega v τ = { (c v τ)⁻¹ • w v τ } ∧
        subSphereMeasure (W v τ) (Omega v τ) = 1))

def CellParameterFacts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    ∀ k : ℕ, 2 ≤ k → k ≤ dim E → ∀ τ ∈ activeSets v k,
      (∀ a ∈ τ, (W v τ).starProjection (signedVector v a) = w v τ ∧
        ‖signedVector v a - w v τ‖ ^ 2 = 1 - c v τ ^ 2) ∧
      w v τ ∈ (affineSpan ℝ (signedPoints v τ) : Set E) ∧
      (∀ y ∈ (affineSpan ℝ (signedPoints v τ) : Set E), ‖w v τ‖ ≤ ‖y‖)

def CellBoundaryTransversality (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    ∀ k l : ℕ, 2 ≤ k → k ≤ l → l ≤ dim E → ∀ τ ∈ activeSets v k, ∀ η ∈ activeSets v l,
    τ ⊆ η → ∀ θ ∈ Omega v η,
      LinearIndependent ℝ (fun a : ↥(η \ τ) => (W v τ).starProjection (signedVector v a.val - basePoint v τ)) ∧
      (∀ a : ↥(η \ τ), ip θ ((W v τ).starProjection (signedVector v a.val - basePoint v τ)) = 0)

def ActiveSubgradient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    ∀ k : ℕ, 2 ≤ k → ∀ τ ∈ activeSets v k, ∀ θ ∈ Omega v τ, ∀ ρ : ℝ, 0 < ρ →
      subgradient (phi (body v)) (ρ • θ) = {y | ∃ a ∈ simplex v τ, y = ρ • (θ - mu v τ θ • a)}

def BlockMapComponents (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    ∀ τ : SignedSet n, ∀ x ∈ (W v τ : Set E), ∀ z ∈ (diffSpan v τ : Set E),
      (W v τ).starProjection (blockMap v τ x z) = x - ip (w v τ) x • w v τ ∧
      (diffSpan v τ).starProjection (blockMap v τ x z) = -ip (w v τ) x • z

def StratumCoverage (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 2 ≤ n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    (volume : Measure E) (body v \ (⋃ k ∈ levelIndices (dim E), ⋃ τ ∈ activeSets v k, stratumImage v τ)) = 0 ∧
    (∀ k ∈ levelIndices (dim E), ∀ τ ∈ activeSets v k, MeasurableSet (stratumImage v τ) ∧ stratumImage v τ ⊆ body v) ∧
    (∀ k l : ℕ, ∀ τ ∈ activeSets v k, ∀ η ∈ activeSets v l, 2 ≤ k → 2 ≤ l → τ ≠ η →
      (volume : Measure E) (stratumImage v τ ∩ stratumImage v η) = 0)

def Proposition_4_2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 2 ≤ n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    vol (body v) = ∑ k ∈ levelIndices (dim E), levelV v k

def Proposition_5_1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 2 ≤ n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    kappa (dim E) * (1 - moment v) = levelI v 2

def Lemma_5_2 : Prop := ∀ d : ℕ, 3 ≤ d →
  (∀ t : ℝ, 0 ≤ t → t < 1 → qdk d 2 t = 0) ∧
  (∀ k : ℕ, 3 ≤ k → k ≤ d → qdk d k 0 = 0 ∧ ∀ t : ℝ, 0 < t → t < 1 → 0 < qdk d k t)

def ScalarDerivative : Prop := ∀ d : ℕ, 3 ≤ d →
  (∀ t : ℝ, 0 ≤ t → t < 1 → fdk d 2 t = (Real.rpow (1 - t ^ 2) (1 - (d : ℝ) / 2) - 1) / ((d : ℝ) - 2)) ∧
  (∀ k : ℕ, 3 ≤ k → k < d → ∀ t : ℝ, 0 < t → t < 1 →
    HasDerivAt (qdk d k) (((d : ℝ) - k) * fdk d k t + t ^ k * Real.rpow (1 - t ^ 2) (-(d : ℝ) / 2)) t) ∧
  (∀ t : ℝ, 0 < t → t < 1 → HasDerivAt (qdk d d) (t ^ d * Real.rpow (1 - t ^ 2) (-(d : ℝ) / 2)) t)

def Lemma_5_3 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    ∀ k : ℕ, 2 ≤ k → k < dim E → ∀ τ ∈ activeSets v k,
      (∀ θ ∈ Omega v τ,
        ‖w v τ - mu v τ θ • θ‖ ^ 2 = c v τ ^ 2 - mu v τ θ ^ 2 ∧
        sphereDivOn (W v τ) (fun u => w v τ - mu v τ u • u) θ = -((dim E : ℝ) - k) * mu v τ θ ∧
        ((k : ℝ) - 1) * fdk (dim E) (k - 1) (mu v τ θ) - (1 - c v τ ^ 2) * kernel (dim E) k (mu v τ θ) =
          sphereDivOn (W v τ) (cellField v τ k) θ + qdk (dim E) k (mu v τ θ)) ∧
      activeIntegral v τ (sphereDivOn (W v τ) (cellField v τ k)) = cellBoundaryFlux v τ k

def Lemma_5_4 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    ∀ k : ℕ, 2 ≤ k → k < dim E → ∀ η ∈ activeSets v (k + 1),
      (∀ a ∈ η, η.erase a ∈ activeSets v k ∧ Omega v η ⊆ closure (Omega v (η.erase a)) ∧
        (∀ θ ∈ Omega v η, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
          radialDirection (θ + t • faceNormal v (η.erase a) a) ∈ Omega v (η.erase a))) ∧
      (∑ a ∈ η, area v (η.erase a) * faceFlux v (η.erase a) a) = (k : ℝ) * area v η

def Recurrence (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 2 ≤ n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    (∀ k : ℕ, 2 ≤ k → k < dim E → levelI v k - levelV v k = levelQ v k + levelI v (k + 1)) ∧
    levelQ v 2 = 0 ∧ levelI v (dim E) - levelV v (dim E) =
      (∑ τ ∈ activeSets v (dim E), area v τ * qdk (dim E) (dim E) (c v τ)) / (dim E : ℝ)

def GenericCorrection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    correction v = explicitCorrection v ∧ 0 ≤ correction v ∧
    (correction v = 0 ↔ ∀ k : ℕ, 3 ≤ k → k ≤ dim E → activeSets v k = ∅)

def GaussianFieldDivergence (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ a : E, ‖a‖ = 1 → ∀ x : E,
    LinearMap.trace ℝ E (fderiv ℝ (gaussianField a) x).toLinearMap =
      (1 - ip a x ^ 2) * gaussianDensity E x

def WinnerConesAE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ n : ℕ, 2 ≤ n → ∀ v : UnitConfig E n, unitNormals v → distinctLines v →
    ∀ᵐ x ∂(volume : Measure E), ∃! p : (Fin n → Bool) × Fin n,
      x ∈ interior (winnerCone v p.1 p.2)

def GaussianInterfaceRadial : Prop := ∀ d : ℕ, 2 ≤ d →
  Real.rpow (2 * Real.pi) (-(d : ℝ) / 2) *
    (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (d - 1) * Real.exp (-ρ ^ 2 / 2)) = 1 / ((d : ℝ) * kappa d)

def ZeroBoundaryLimit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → AGP v →
    ∀ k : ℕ, 2 ≤ k → k < dim E → ∀ τ ∈ activeSets v k,
      Filter.Tendsto (zeroLatitudeFlux v τ k) (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)

end ConvexGaussianLean.Spec

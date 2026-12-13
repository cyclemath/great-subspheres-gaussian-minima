import ConvexGaussianLean.Definitions.Measure

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean
abbrev SignedLabel (n : ℕ) := Fin n × Bool
abbrev SignedSet (n : ℕ) := Finset (SignedLabel n)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (v : UnitConfig E n)

def signedVector (a : SignedLabel n) : E := if a.2 then v a.1 else -v a.1

def onePerIndex (τ : SignedSet n) : Prop :=
  ∀ a ∈ τ, ∀ b ∈ τ, a.1 = b.1 → a = b

def AGP : Prop := ∀ τ : SignedSet n, onePerIndex τ → τ.card ≤ min n (dim E + 1) →
  AffineIndependent ℝ (fun a : ↥τ => signedVector v a.val)

def signedPoints (τ : SignedSet n) : Set E := signedVector v '' (τ : Set (SignedLabel n))

def diffSpan (τ : SignedSet n) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ a ∈ τ, ∃ b ∈ τ, x = signedVector v a - signedVector v b}

def W (τ : SignedSet n) : Submodule ℝ E := (diffSpan v τ)ᗮ

def basePoint (τ : SignedSet n) : E := by
  classical
  exact if h : τ.Nonempty then signedVector v (Classical.choose h) else 0

def w (τ : SignedSet n) : E := (W v τ).starProjection (basePoint v τ)

def c (τ : SignedSet n) : ℝ := ‖w v τ‖

def mu (τ : SignedSet n) (θ : E) : ℝ := ip (w v τ) θ

def simplex (τ : SignedSet n) : Set E := convexHull ℝ (signedPoints v τ)

def area (τ : SignedSet n) : ℝ := affineVol (diffSpan v τ) (w v τ) (simplex v τ)

def Omega (τ : SignedSet n) : Set E :=
  {θ | θ ∈ (W v τ : Set E) ∧ ‖θ‖ = 1 ∧ 0 < mu v τ θ ∧
    ∀ i : Fin n, (∀ a ∈ τ, a.1 ≠ i) → mu v τ θ < |ip (v i) θ|}

def activeSets (k : ℕ) : Finset (SignedSet n) := by
  classical
  exact (Finset.univ : Finset (SignedLabel n)).powerset.filter
    (fun τ => onePerIndex τ ∧ τ.card = k ∧ (Omega v τ).Nonempty)

def activeIntegral (τ : SignedSet n) (f : E → ℝ) : ℝ :=
  ∫ θ in Omega v τ, f θ ∂(subSphereMeasure (W v τ))

def levelIndices (d : ℕ) : Finset ℕ := Finset.Icc 2 d

def kernel (d k : ℕ) (t : ℝ) : ℝ := t ^ (k - 1) / Real.rpow (1 - t ^ 2) ((d : ℝ) / 2)

/-- Only f_{d,1}, ..., f_{d,d-1} are in the source domain. -/
def fdk (d k : ℕ) (t : ℝ) : ℝ := if k = 1 then t else if 2 ≤ k ∧ k < d then ∫ s in 0..t, kernel d k s else 0

def qdk (d k : ℕ) (t : ℝ) : ℝ :=
  ((k : ℝ) - 1) * fdk d (k - 1) t - t ^ (k - 1) * Real.rpow (1 - t ^ 2) (1 - (d : ℝ) / 2) +
    (if k = d then 0 else ((d : ℝ) - k) * t * fdk d k t)

def levelV (k : ℕ) : ℝ := (∑ τ ∈ activeSets v k,
  area v τ * (1 - c v τ ^ 2) * activeIntegral v τ (fun θ => kernel (dim E) k (mu v τ θ))) / (dim E : ℝ)

def levelI (k : ℕ) : ℝ := (∑ τ ∈ activeSets v k,
  area v τ * activeIntegral v τ (fun θ => ((k : ℝ) - 1) * fdk (dim E) (k - 1) (mu v τ θ))) / (dim E : ℝ)

def levelQ (k : ℕ) : ℝ := (∑ τ ∈ activeSets v k,
  area v τ * activeIntegral v τ (fun θ => qdk (dim E) k (mu v τ θ))) / (dim E : ℝ)

def explicitCorrection : ℝ :=
  (∑ k ∈ Finset.Icc 3 (dim E - 1), levelQ v k) +
    (∑ τ ∈ activeSets v (dim E), area v τ * qdk (dim E) (dim E) (c v τ)) / (dim E : ℝ)

def faceNormal (τ : SignedSet n) (a : SignedLabel n) : E :=
  radialDirection ((W v τ).starProjection (signedVector v a - basePoint v τ))

def faceFlux (τ : SignedSet n) (a : SignedLabel n) : ℝ :=
  ip (w v τ) (-faceNormal v τ a)

def winnerCone (s : Fin n → Bool) (i : Fin n) : Set E :=
  {x | 0 ≤ ip (signedVector v (i,s i)) x ∧
    ∀ j, ip (signedVector v (i,s i)) x ≤ ip (signedVector v (j,s j)) x}

def blockMap (τ : SignedSet n) (x z : E) : E :=
  x - ip (w v τ) x • w v τ - ip (w v τ) x • z

def positiveActiveLabels (θ : E) : SignedSet n := by
  classical
  exact Finset.univ.filter (fun a => 0 < minProjection v θ ∧ ip (signedVector v a) θ = minProjection v θ)

def signedCell (τ : SignedSet n) (s : Fin n → Bool) : Set E :=
  {θ | θ ∈ (W v τ : Set E) ∧ ‖θ‖ = 1 ∧ 0 < mu v τ θ ∧
    ∀ i : Fin n, (∀ a ∈ τ, a.1 ≠ i) → mu v τ θ < ip (signedVector v (i, s i)) θ}

def cellField (τ : SignedSet n) (k : ℕ) (θ : E) : E :=
  fdk (dim E) k (mu v τ θ) • (w v τ - mu v τ θ • θ)

def sphereDivOn (L : Submodule ℝ E) (Y : E → E) (θ : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (fun x => Y (radialDirection (L.starProjection x))) θ).toLinearMap

def cellBoundaryFlux (τ : SignedSet n) (k : ℕ) : ℝ := by
  classical
  exact ∑ η ∈ (activeSets v (k + 1)).filter (fun η => τ ⊆ η),
    (∑ a ∈ η \ τ, faceFlux v τ a) *
      activeIntegral v η (fun θ => fdk (dim E) k (mu v η θ))

def stratumImage (τ : SignedSet n) : Set E :=
  subgradientImage (phi (body v)) {x | x ∈ polar (body v) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ ∈ Omega v τ, x = ρ • θ}

def gaussianField (a x : E) : E := (ip a x * gaussianDensity E x) • a

/-- Spherical latitude in W orthogonal to w, parameterized by the unit sphere of L. -/
def latitudeSubspace (τ : SignedSet n) : Submodule ℝ E :=
  W v τ ⊓ (Submodule.span ℝ {w v τ})ᗮ

def latitudePoint (τ : SignedSet n) (ε : ℝ) (u : E) : E :=
  (ε / c v τ ^ 2) • w v τ + Real.sqrt (1 - (ε / c v τ) ^ 2) • u

/-- Outward signed flux of the artificial μ=ε boundary of μ>ε. Its geometric
    measure comes from a translated and scaled latitude sphere. -/
def zeroLatitudeFlux (τ : SignedSet n) (k : ℕ) (ε : ℝ) : ℝ :=
  let L := latitudeSubspace v τ
  let r := Real.sqrt (1 - (ε / c v τ) ^ 2)
  (r ^ (dim L - 1)) * (-Real.sqrt (c v τ ^ 2 - ε ^ 2)) * fdk (dim E) k ε *
    ((subSphereMeasure L) {u | latitudePoint v τ ε u ∈ Omega v τ}).toReal

end ConvexGaussianLean

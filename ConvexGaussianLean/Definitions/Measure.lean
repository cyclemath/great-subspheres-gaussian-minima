import ConvexGaussianLean.Definitions.Core

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def dim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Module.finrank ℝ E

def vol (A : Set E) : ℝ := ((volume : Measure E) A).toReal

def kappa (d : ℕ) : ℝ := vol (ball (Ambient d))

def affineVol (D : Submodule ℝ E) (w : E) (A : Set E) : ℝ :=
  vol {z : D | w + (z : E) ∈ A}

def radialDirection (x : E) : E := ‖x‖⁻¹ • x

/-- Cone surface measure, on the ambient space, supported on the unit sphere.
    Equality with unnormalized surface measure is an explicit B005 obligation. -/
def sphereMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (dim E : ℝ≥0∞) • Measure.map radialDirection
    ((volume : Measure E).restrict (Metric.ball 0 1 \ {0}))

def normalizedSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  ((sphereMeasure E) Set.univ)⁻¹ • sphereMeasure E

def subSphereMeasure (W : Submodule ℝ E) : Measure E :=
  Measure.map (fun x : W => (x : E)) (sphereMeasure W)

def gaussianDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) : ℝ :=
  Real.rpow (2 * Real.pi) (-(dim E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

def stdLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  (volume : Measure E).withDensity (fun x => ENNReal.ofReal (gaussianDensity E x))

def scalarGaussianLaw (σ : ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => σ * x) (stdLaw ℝ)

def jointProjectionLaw {n : ℕ} (v : UnitConfig E n) : Measure (Fin n → ℝ) :=
  Measure.map (fun x : E => fun i => ip x (v i)) (stdLaw E)

def minLaw {n : ℕ} (v : UnitConfig E n) : Measure ℝ :=
  Measure.map (minProjection v) (stdLaw E)

def moment {n : ℕ} (v : UnitConfig E n) : ℝ :=
  ∫ x, minProjection v x ^ 2 ∂(stdLaw E)

def correction {n : ℕ} (v : UnitConfig E n) : ℝ :=
  kappa (dim E) * (1 - moment v) - vol (body v)

/-- A canonical representative of the Gram law, chosen only from a Gram factorization.
    Existence and independence are separate targets; no result is stored in this definition. -/
def gramFactor {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : UnitConfig (Ambient n) n := by
  classical
  exact if h : ∃ v : UnitConfig (Ambient n) n, gram v = S then Classical.choose h else fun _ => 0

def correlationLaw {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  jointProjectionLaw (gramFactor S)

def correlationMinLaw {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Measure ℝ :=
  minLaw (gramFactor S)

def correlationMoment {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  moment (gramFactor S)

def cdf (μ : Measure ℝ) (t : ℝ) : ℝ := (μ (Set.Iic t)).toReal

/-- Steiner polynomial interpolated at d+1 distinct positive real nodes.
    Its identity on all t≥0 is NOT part of its definition. -/
def steinerPolynomial (K : Set E) : Polynomial ℝ := by
  classical
  exact ∑ i : Fin (dim E + 1),
    Polynomial.C (vol (parallelBody K ((i.val : ℝ) + 1))) *
      ∏ j ∈ (Finset.univ.erase i),
        (Polynomial.X - Polynomial.C ((j.val : ℝ) + 1)) *
          Polynomial.C (((i.val : ℝ) - (j.val : ℝ))⁻¹)

def intrinsicVolume (K : Set E) (j : ℕ) : ℝ :=
  if j ≤ dim E then (steinerPolynomial K).coeff (dim E - j) / kappa (dim E - j) else 0

/-- Norm of the tangential restriction of the derivative of homogeneous support.
    At nondifferentiability points fderiv is totalized; the AE gradient bridge is B066. -/
def sphereGradNorm (K : Set E) (u : E) : ℝ :=
  sSup {r : ℝ | ∃ t : E, ‖t‖ ≤ 1 ∧ ip u t = 0 ∧
    r = |(fderiv ℝ (support K) u) t|}

/-- Ambient derivative trace of the degree-zero radial extension. -/
def sphereDiv (Y : E → E) (u : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (fun x => Y (radialDirection x)) u).toLinearMap

/-- The Riesz vector of the derivative; existence and uniqueness follow from finite dimension,
    not from the definition. Outside the existence branch the value is zero. -/
def supportDerivativeVector (K : Set E) (u : E) : E := by
  classical
  exact if h : ∃ p : E, ∀ t : E, ip p t = (fderiv ℝ (support K) u) t then Classical.choose h else 0

def sphereGrad (K : Set E) (u : E) : E :=
  supportDerivativeVector K u - ip (supportDerivativeVector K u) u • u

/-- Distributional characterization on the unit sphere, via smooth tangent test fields.
    The correspondence with local weak derivatives remains a B066 proof obligation. -/
def weakSphereGradient (K : Set E) (g : E → E) : Prop :=
  Integrable g (sphereMeasure E) ∧ Integrable (fun u => ‖g u‖ ^ 2) (sphereMeasure E) ∧
  (∀ᵐ u ∂(sphereMeasure E), ip u (g u) = 0) ∧
  (∀ Y : E → E, ContDiff ℝ 1 Y → (∀ u ∈ sphere E, ip u (Y u) = 0) →
    (∫ u : E, ip (g u) (Y u) ∂(sphereMeasure E)) =
      -(∫ u : E, support K u * sphereDiv Y u ∂(sphereMeasure E)))

end ConvexGaussianLean

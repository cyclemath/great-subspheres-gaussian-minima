import ConvexGaussianLean.Statements.Core

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean.Spec

def Steiner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ t : ℝ, 0 ≤ t → vol (parallelBody K t) = (steinerPolynomial K).eval t ∧
      vol (parallelBody K t) = ∑ j ∈ Finset.range (dim E + 1),
        kappa (dim E - j) * intrinsicVolume K j * t ^ (dim E - j)) ∧
    (∀ P : Polynomial ℝ, P.natDegree ≤ dim E →
      (∀ t : ℝ, 0 ≤ t → P.eval t = vol (parallelBody K t)) → P = steinerPolynomial K) ∧
    (steinerPolynomial K).natDegree ≤ dim E ∧ intrinsicVolume K (dim E) = vol K

def SupportGradientAE (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  0 < dim E → ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ᵐ u ∂(sphereMeasure E), DifferentiableAt ℝ (support K) u) ∧
    Integrable (fun u => sphereGradNorm K u ^ 2) (sphereMeasure E)

def Lemma_2_2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    intrinsicVolume K 2 = Real.pi / ((dim E : ℝ) * kappa (dim E)) *
      (∫ u : E, ((dim E : ℝ) - 1) * support K u ^ 2 - sphereGradNorm K u ^ 2 ∂(sphereMeasure E))

def ActiveGradientSquare (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
    ∀ᵐ u ∂(sphereMeasure E), sphereGradNorm (body v) u ^ 2 = minProjection v u ^ 2

def Proposition_1_2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → intrinsicVolume (ball E) 2 = Real.pi * ((dim E : ℝ) - 1) ∧
    (∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v →
      intrinsicVolume (body v) 2 = Real.pi * ((dim E : ℝ) - 1 - moment v) ∧
      (vol (body v) ≤ kappa (dim E) * (1 - moment v) ↔
        vol (body v) ≤ kappa (dim E) / Real.pi * (intrinsicVolume (body v) 2 - Real.pi * ((dim E : ℝ) - 2))))

def WeakGradientBridge (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ᵐ u ∂(sphereMeasure E), ‖sphereGrad K u‖ = sphereGradNorm K u) ∧
    weakSphereGradient K (sphereGrad K) ∧
    (∀ g : E → E, weakSphereGradient K g → g =ᵐ[sphereMeasure E] sphereGrad K)

def PlanarSupportArea (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  dim E = 2 → ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    vol K = (∫ u : E, support K u ^ 2 - sphereGradNorm K u ^ 2 ∂(sphereMeasure E)) / 2

end ConvexGaussianLean.Spec

namespace ConvexGaussianLean
namespace Spec
/-- Gaussian sampling of the uniformly random two-plane in Kubota's j=2 formula.
    Uniformity/invariance and measurability are independent obligations B071–072. -/
def KubotaTwo (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  2 ≤ dim E → ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ᵐ p ∂((stdLaw E).prod (stdLaw E)), dim (gaussianPlane p) = 2) ∧
    Integrable (planeProjectionArea K) ((stdLaw E).prod (stdLaw E)) ∧
    intrinsicVolume K 2 = ((dim E : ℝ) - 1) *
      (∫ p : E × E, planeProjectionArea K p ∂((stdLaw E).prod (stdLaw E)))

end Spec
end ConvexGaussianLean

import Mathlib

/-! Mathematical objects only. All results about them belong to Statements or later Proofs. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev UnitConfig (E : Type*) (n : ℕ) := Fin n → E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unitNormals {n : ℕ} (v : UnitConfig E n) : Prop := ∀ i, ‖v i‖ = 1

def ip (x y : E) : ℝ := ⟪x, y⟫

def ball (E : Type*) [NormedAddCommGroup E] : Set E := Metric.closedBall 0 1

def sphere (E : Type*) [NormedAddCommGroup E] : Set E := Metric.sphere 0 1

def disk (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ ip x v = 0}

def body {n : ℕ} (v : UnitConfig E n) : Set E :=
  convexHull ℝ (⋃ i, disk (v i))

def sphereHull {n : ℕ} (v : UnitConfig E n) : Set E :=
  convexHull ℝ (⋃ i, {x : E | ‖x‖ = 1 ∧ ip x (v i) = 0})

def minProjection {n : ℕ} (v : UnitConfig E n) (x : E) : ℝ :=
  sInf (Set.range fun i => |ip x (v i)|)

def support (K : Set E) (x : E) : ℝ := sSup (ip x '' K)

def polar (K : Set E) : Set E := {x | ∀ y ∈ K, ip x y ≤ 1}

def wedge (x y : E) : ℝ := Real.sqrt (‖x‖ ^ 2 * ‖y‖ ^ 2 - ip x y ^ 2)

def sinePolar (K : Set E) : Set E := {x | ∀ y ∈ K, wedge x y ≤ 1}

def normalHull {n : ℕ} (v : UnitConfig E n) : Set E :=
  convexHull ℝ (Set.range v ∪ Set.range (fun i => -v i))

def unitHyperplaneProjection (v x : E) : E := x - ip x v • v

def sameLine (a b : E) : Prop := a = b ∨ a = -b

def distinctLines {n : ℕ} (v : UnitConfig E n) : Prop :=
  ∀ i j, sameLine (v i) (v j) → i = j

def sameLineFamily {n m : ℕ} (v : UnitConfig E n) (w : UnitConfig E m) : Prop :=
  (∀ i, ∃ j, sameLine (v i) (w j)) ∧ (∀ j, ∃ i, sameLine (v i) (w j))

def normalSpan {n : ℕ} (v : UnitConfig E n) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range v)

def gram {n : ℕ} (v : UnitConfig E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ip (v i) (v j)

def correlation {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, S i j = S j i) ∧ (∀ i, S i i = 1) ∧
  (∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * S i j * x j)

def symmetric (K : Set E) : Prop := ∀ x, x ∈ K ↔ -x ∈ K

def phi (K : Set E) (x : E) : ℝ := support K x ^ 2 / 2

/-- Extended gauge. An empty feasible set has infimum ⊤. -/
def gauge (K : Set E) (y : E) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧
    ∃ z ∈ K, y = r • z}

def conjugate (f : E → ℝ) (y : E) : EReal :=
  sSup (Set.range fun x : E => ((ip x y - f x : ℝ) : EReal))

def subgradient (f : E → ℝ) (x : E) : Set E :=
  {y | ∀ z, f x + ip y (z - x) ≤ f z}

def subgradientImage (f : E → ℝ) (A : Set E) : Set E :=
  {y | ∃ x ∈ A, y ∈ subgradient f x}

def parallelBody (K : Set E) (t : ℝ) : Set E :=
  {x | ∃ y ∈ K, ∃ z : E, ‖z‖ ≤ 1 ∧ x = y + t • z}

end ConvexGaussianLean

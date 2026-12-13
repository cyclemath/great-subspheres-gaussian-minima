import ConvexGaussianLean.Definitions.Active

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {n : ℕ} (v : UnitConfig E n)

def rankNormals : UnitConfig (normalSpan v) n := fun i =>
  ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩

def positiveActivePoints (θ : E) : Set E :=
  {a | ∃ i : Fin n, (a = v i ∨ a = -v i) ∧ ip θ a = minProjection v θ ∧ 0 < minProjection v θ}

def positiveVertices : Set E := {θ | ‖θ‖ = 1 ∧ 0 < minProjection v θ ∧
  ∃ a ∈ positiveActivePoints v θ, ∃ b ∈ positiveActivePoints v θ,
    ∃ c' ∈ positiveActivePoints v θ, a ≠ b ∧ a ≠ c' ∧ b ≠ c'}

def activePolygon (θ : E) : Set E := convexHull ℝ (positiveActivePoints v θ)

def tangentSubspace (θ : E) : Submodule ℝ E := (Submodule.span ℝ {θ})ᗮ

def polygonArea (θ : E) : ℝ :=
  affineVol (tangentSubspace θ) (minProjection v θ • θ) (activePolygon v θ)

def polygonRadius (θ : E) : ℝ := Real.sqrt (1 - minProjection v θ ^ 2)

def polygonWeight (θ : E) : ℝ := polygonArea v θ * (1 - polygonRadius v θ) ^ 2 / polygonRadius v θ

def antipodalPairs (S : Finset E) : Finset (Finset E) := by
  classical
  exact S.image (fun θ => {θ, -θ})

def pairWeight (p : Finset E) : ℝ := (∑ θ ∈ p, polygonWeight v θ) / 2

def cn (n : ℕ) : ℝ := 1 - (n : ℝ) / Real.pi * Real.sin (Real.pi / n)

def cosineNormals (d n : ℕ) : UnitConfig (Ambient d) n := fun i =>
  WithLp.toLp 2 (fun j : Fin d =>
    if j.val = 0 then Real.cos ((i.val : ℝ) * Real.pi / n)
    else if j.val = 1 then Real.sin ((i.val : ℝ) * Real.pi / n) else 0)

def tetraNormals : UnitConfig (Ambient 3) 4 := fun i =>
  WithLp.toLp 2 (fun j : Fin 3 =>
    (if i.val = 0 ∨ i.val = j.val + 1 then 1 else -1) / Real.sqrt 3)

def zone (a : E) (α : ℝ) : Set E := {u | ‖u‖ = 1 ∧ |ip u a| ≤ Real.sin α}

def zoneUnion (α : ℝ) : Set E := ⋃ i, zone (v i) α

def zoneMass (α : ℝ) : ℝ := ((normalizedSphere E) (zoneUnion v α)).toReal

def zoneComparison (d n : ℕ) : Prop := ∀ v : UnitConfig (Ambient d) n, unitNormals v →
  ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / 2 → zoneMass v α ≤ zoneMass (cosineNormals d n) α

def stochasticComparison (d n : ℕ) : Prop := ∀ S : Matrix (Fin n) (Fin n) ℝ,
  correlation S → S.rank ≤ d → ∀ t : ℝ, 0 ≤ t →
    cdf (correlationMinLaw S) t ≤ cdf (minLaw (cosineNormals d n)) t

def momentComparison (d n : ℕ) : Prop := ∀ S : Matrix (Fin n) (Fin n) ℝ,
  correlation S → S.rank ≤ d → cn n ≤ correlationMoment S

def volumeBound (d n : ℕ) : ℝ := kappa d * (n : ℝ) / Real.pi * Real.sin (Real.pi / n)

/-- Supporting edge of a finite cyclic vertex set. Strict inequalities at all other
    vertices distinguish genuine polygon edges from diagonals. -/
def inwardEdgeNormal (P F : Finset E) (θ e : E) : Prop :=
  ‖e‖ = 1 ∧ ip e θ = 0 ∧
  (∀ a ∈ F, ∀ b ∈ F, ip e a = ip e b) ∧
  (∀ a ∈ F, ∀ b ∈ P, b ∉ F → ip e a < ip e b)

def polygonEdges (P : Finset E) (θ : E) : Finset (Finset E) := by
  classical
  exact P.powerset.filter (fun F => F.card = 2 ∧ ∃ e, inwardEdgeNormal P F θ e)

def edgeNormal (P F : Finset E) (θ : E) : E := by
  classical
  exact if h : ∃ e, inwardEdgeNormal P F θ e then Classical.choose h else 0

def edgeLength (F : Finset E) : ℝ :=
  sSup {r : ℝ | ∃ a ∈ F, ∃ b ∈ F, r = ‖a - b‖}

def edgePoint (F : Finset E) : E := by
  classical
  exact if h : F.Nonempty then Classical.choose h else 0

def polygonEdgeFlux (θ : E) (P F : Finset E) : ℝ :=
  edgeLength F * ip (edgePoint F - minProjection v θ • θ) (-edgeNormal P F θ)

def vertexImage (θ : E) : Set E :=
  subgradientImage (phi (body v)) {x | x ∈ polar (body v) ∧ ∃ ρ : ℝ, 0 < ρ ∧ x = ρ • θ}

def radiusLaw (d : ℕ) : Measure ℝ := Measure.map (fun x : Ambient d => ‖x‖) (stdLaw (Ambient d))

def uniformGapLaw (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (2 * (n : ℝ) / Real.pi) • (volume : Measure ℝ).restrict (Set.Icc 0 (Real.pi / (2 * n)))

def cosineModelLaw (n : ℕ) : Measure ℝ :=
  Measure.map (fun x : ℝ × ℝ => x.1 * Real.sin x.2) ((radiusLaw 2).prod (uniformGapLaw n))

def radialThreshold (t ρ : ℝ) : ℝ := if ρ ≤ t then Real.pi / 2 else Real.arcsin (t / ρ)

def gaussianPlane (p : E × E) : Submodule ℝ E := Submodule.span ℝ {p.1, p.2}

def planeProjectionArea (K : Set E) (p : E × E) : ℝ :=
  let L := gaussianPlane p
  if dim L = 2 then affineVol L 0 (L.starProjection '' K) else 0

def antipodalSignedSet {n : ℕ} (τ : SignedSet n) : SignedSet n :=
  τ.image (fun a => (a.1, !a.2))

def signedTripleWeight {n : ℕ} (v : UnitConfig (Ambient 3) n) (τ : SignedSet n) : ℝ :=
  let r := Real.sqrt (1 - c v τ ^ 2)
  2 * area v τ * (1 - r) ^ 2 / (3 * r)

def axial : Set (Ambient 3) := {θ | ‖θ‖ = 1 ∧ ∃ j : Fin 3, |θ j| = 1}
def diagonal : Set (Ambient 3) := {θ | ∀ j : Fin 3, |θ j| = 1 / Real.sqrt 3}

end ConvexGaussianLean

import ConvexGaussianLean.Statements.Active
import ConvexGaussianLean.Statements.Intrinsic

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
namespace ConvexGaussianLean.Spec

def Proposition_6_1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n →
    ContinuousOn (fun v : UnitConfig E n => correction v) {v | unitNormals v} ∧
    (∀ v : UnitConfig E n, unitNormals v → 0 ≤ correction v)

def RankSupportBody (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → 2 ≤ dim (normalSpan v) →
    let L := normalSpan v
    let F := Lᗮ
    let K := body (rankNormals v)
    (∀ x : L, ∀ z : F, support (body v) ((x : E) + (z : E)) ^ 2 = support K x ^ 2 + ‖z‖ ^ 2) ∧
    body v = {y | ∃ x : L, ∃ z : F, y = (x : E) + (z : E) ∧
      gauge K x ≠ ⊤ ∧ (gauge K x).toReal ^ 2 + ‖z‖ ^ 2 ≤ 1}

def Proposition_6_2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  RankSupportBody E ∧
  (∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → 2 ≤ dim (normalSpan v) →
    vol (body v) / kappa (dim E) = vol (body (rankNormals v)) / kappa (dim (normalSpan v)) ∧
    minLaw v = minLaw (rankNormals v) ∧ moment v = moment (rankNormals v) ∧
    (3 ≤ dim (normalSpan v) → correction v / kappa (dim E) = correction (rankNormals v) / kappa (dim (normalSpan v))))

def RankFiberIntegral (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → 2 ≤ dim (normalSpan v) →
    let L := normalSpan v
    let F := Lᗮ
    let f := fun z : F => Real.rpow (1 - ‖z‖ ^ 2) ((dim L : ℝ) / 2)
    (∫ z in ball F, f z) = kappa (dim E) / kappa (dim L) ∧
    vol (body v) = vol (body (rankNormals v)) * (∫ z in ball F, f z)

def Proposition_6_3 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  3 ≤ dim E → ∀ n : ℕ, 0 < n → ∀ v : UnitConfig E n, unitNormals v → (gram v).rank ≤ 2 → correction v = 0

def Q33 : Prop := ∀ t : ℝ, 0 ≤ t → t < 1 →
  let r := Real.sqrt (1 - t ^ 2)
  qdk 3 3 t = (1 - r) ^ 2 / r ∧ fdk 3 2 t = 1 / r - 1

/-- Label deduplication is built into the point set, not imposed on the input list. -/
def Proposition_7_1 : Prop := ∀ n : ℕ, 0 < n → ∀ v : UnitConfig (Ambient 3) n, unitNormals v →
  (positiveVertices v).Finite ∧
  (∀ θ ∈ positiveVertices v,
    (positiveActivePoints v θ).Finite ∧ 0 < polygonArea v θ ∧ 0 < polygonRadius v θ ∧ polygonRadius v θ < 1 ∧
    dim (affineSpan ℝ (positiveActivePoints v θ)).direction = 2 ∧
    (∀ a ∈ positiveActivePoints v θ, ip θ a = minProjection v θ ∧ ‖a - minProjection v θ • θ‖ = polygonRadius v θ) ∧
    -θ ∈ positiveVertices v ∧ activePolygon v (-θ) = (fun a : Ambient 3 => -a) '' activePolygon v θ ∧
    polygonArea v (-θ) = polygonArea v θ ∧ polygonRadius v (-θ) = polygonRadius v θ) ∧
  (∀ S : Finset (Ambient 3), (S : Set (Ambient 3)) = positiveVertices v →
    correction v = (∑ θ ∈ S, polygonWeight v θ) / 3 ∧
    correction v = 2 / 3 * ∑ p ∈ antipodalPairs S, pairWeight v p) ∧
  (correction v = 0 ↔ positiveVertices v = ∅) ∧
  ((gram v).rank ≤ 2 → positiveVertices v = ∅)

def PolygonDedup : Prop := ∀ n m : ℕ, 0 < n → 0 < m →
  ∀ (v : UnitConfig (Ambient 3) n) (v' : UnitConfig (Ambient 3) m),
  unitNormals v → unitNormals v' → distinctLines v' → sameLineFamily v v' →
  positiveVertices v = {θ | ‖θ‖ = 1 ∧ 0 < minProjection v' θ ∧
    ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |ip θ (v' i)| = minProjection v' θ ∧ |ip θ (v' j)| = minProjection v' θ ∧ |ip θ (v' k)| = minProjection v' θ} ∧
  (∀ θ, positiveActivePoints v θ = positiveActivePoints v' θ)

def SignedTripleFormula : Prop := by
  classical
  exact ∀ n : ℕ, 0 < n → ∀ v : UnitConfig (Ambient 3) n, unitNormals v → AGP v →
    correction v = (∑ τ ∈ activeSets v 3, signedTripleWeight v τ) / 2 ∧
    correction v = ∑ p ∈ (activeSets v 3).image (fun τ => ({τ, antipodalSignedSet τ} : Finset (SignedSet n))),
      (∑ τ ∈ p, signedTripleWeight v τ) / 2

def TetrahedronCheck : Prop :=
  unitNormals tetraNormals ∧ positiveVertices tetraNormals = axial ∪ diagonal ∧
  axial.ncard = 6 ∧ diagonal.ncard = 8 ∧
  (∀ θ ∈ axial, minProjection tetraNormals θ = 1 / Real.sqrt 3 ∧ polygonArea tetraNormals θ = 4 / 3 ∧
    (positiveActivePoints tetraNormals θ).ncard = 4) ∧
  (∀ θ ∈ diagonal, minProjection tetraNormals θ = 1 / 3 ∧ polygonArea tetraNormals θ = 2 / Real.sqrt 3 ∧
    (positiveActivePoints tetraNormals θ).ncard = 3) ∧
  correction tetraNormals = 8 / 3 * qdk 3 3 (1 / Real.sqrt 3) + 16 / (3 * Real.sqrt 3) * qdk 3 3 (1 / 3)

def SquareTripleOvercount : Prop := by
  classical
  exact ∀ θ ∈ axial, ∀ S : Finset (Ambient 3), (S : Set (Ambient 3)) = positiveActivePoints tetraNormals θ →
    (∑ T ∈ S.powerset.filter (fun T => T.card = 3),
      affineVol (tangentSubspace θ) (minProjection tetraNormals θ • θ) (convexHull ℝ (T : Set (Ambient 3)))) =
      2 * polygonArea tetraNormals θ

def TriangleParameters : Prop := ∀ n : ℕ, 0 < n → ∀ v : UnitConfig (Ambient 3) n, unitNormals v → AGP v →
  ∀ τ ∈ activeSets v 3, ∀ a ∈ τ, ∀ b ∈ τ, ∀ a' ∈ τ, a ≠ b → a ≠ a' → b ≠ a' →
    2 * area v τ = wedge (signedVector v b - signedVector v a) (signedVector v a' - signedVector v a) ∧
    c v τ = sInf {r : ℝ | ∃ x ∈ (affineSpan ℝ (signedPoints v τ) : Set (Ambient 3)), r = ‖x‖} ∧
    0 < Real.sqrt (1 - c v τ ^ 2)

def PolygonVolumeFlux : Prop := ∀ n : ℕ, 2 ≤ n → ∀ v : UnitConfig (Ambient 3) n, unitNormals v → distinctLines v →
  kappa 3 * (1 - moment v) = levelI v 2 ∧
  (∀ θ ∈ positiveVertices v, vol (vertexImage v θ) = polygonArea v θ * minProjection v θ ^ 2 / (3 * polygonRadius v θ)) ∧
  (∀ S : Finset (Ambient 3), (S : Set (Ambient 3)) = positiveVertices v →
    vol (body v) = levelV v 2 + ∑ θ ∈ S, vol (vertexImage v θ))

def PolygonEdgeIncidence : Prop := ∀ n : ℕ, 0 < n → ∀ v : UnitConfig (Ambient 3) n, unitNormals v → distinctLines v →
  ∀ θ ∈ positiveVertices v, ∀ P : Finset (Ambient 3), (P : Set (Ambient 3)) = positiveActivePoints v θ →
    (∀ F ∈ polygonEdges P θ, ∃! τ : SignedSet n, τ ∈ activeSets v 2 ∧
      θ ∈ closure (Omega v τ) ∧ signedPoints v τ = (F : Set (Ambient 3))) ∧
    (∀ τ ∈ activeSets v 2, θ ∈ closure (Omega v τ) →
      ∃ F ∈ polygonEdges P θ, signedPoints v τ = (F : Set (Ambient 3)) ∧
        ∀ a ∈ P, a ∉ F → edgeNormal P F θ =
          radialDirection ((W v τ).starProjection (a - edgePoint F))) ∧
    (∑ F ∈ polygonEdges P θ, polygonEdgeFlux v θ P F) = 2 * polygonArea v θ

end ConvexGaussianLean.Spec

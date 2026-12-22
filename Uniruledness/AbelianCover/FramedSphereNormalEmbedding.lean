import Uniruledness.AbelianCover.SurgeryCylinderCoordinates
import Uniruledness.AbelianCover.RiemannianTangentIsometryCoordinates

/-! A smoothly framed normal bundle, expressed with native tangent vectors. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type u) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

/-- Express a native normal frame in the preferred ambient chart. -/
def framedSphereNormalCoordinateFrame (s : Sphere E → M)
    (N : ∀ x : Sphere E, V →L[ℝ] TangentSpace (Model I) (s x)) (a : M) (p : Sphere E) :
    (Fin m → ℝ) → V →L[ℝ] (I → ℝ) := fun z =>
  let y := (surgeryCylinderSphereChart (k := m) p).symm z
  (mfderiv (Model I) (Model I) (chartAt (I → ℝ) a) (s y)).comp (N y)

/-- A smooth injective immersion of the surgery sphere, with a smooth
orthonormal framing perpendicular to its tangent bundle. -/
structure FramedSphereNormalEmbedding (G : NativeMetric (I := I) (M := M)) (E V : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (m : ℕ) [Fact (Module.finrank ℝ E = m + 1)] where
  embedding : Sphere E → M
  injective : Function.Injective embedding
  smooth : ContMDiff (𝓡 m) (Model I) ∞ embedding
  immersion : ∀ p, Function.Injective (mfderiv (𝓡 m) (Model I) embedding p)
  normal : ∀ p : Sphere E, V →L[ℝ] TangentSpace (Model I) (embedding p)
  orthonormal : ∀ p v w, G.inner (embedding p) (normal p v) (normal p w) = ⟪v, w⟫_ℝ
  orthogonal : ∀ p v (u : TangentSpace (𝓡 m) p),
    G.inner (embedding p) (normal p v) (mfderiv (𝓡 m) (Model I) embedding p u) = 0
  normal_smooth : ∀ (a : M) (p : Sphere E) (z : Fin m → ℝ),
    z ∈ (surgeryCylinderSphereChart (k := m) p).target →
    embedding ((surgeryCylinderSphereChart (k := m) p).symm z) ∈ (chartAt (I → ℝ) a).source →
    ContDiffAt ℝ ∞ (framedSphereNormalCoordinateFrame (I := I) embedding normal a p) z

/-- Native phase coordinates of a normal vector, independent of a
choice of chart on the base sphere. -/
def FramedSphereNormalEmbedding.phase {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a : M) (w : Sphere E × V) : (I → ℝ) × (I → ℝ) :=
  (chartAt (I → ℝ) a (S.embedding w.1),
    mfderiv (Model I) (Model I) (chartAt (I → ℝ) a) (S.embedding w.1) (S.normal w.1 w.2))

/-- Zero normal velocity gives the coordinate position of the base point. -/
@[simp] theorem FramedSphereNormalEmbedding.phase_zero {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a : M) (p : Sphere E) :
    S.phase a (p, 0) = (chartAt (I → ℝ) a (S.embedding p), (0 : I → ℝ)) := by
  let D : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model I) (Model I) (chartAt (I → ℝ) a) (S.embedding p)
  let N : V →L[ℝ] (I → ℝ) := S.normal p
  change (_, D (N 0)) = _
  simp only [map_zero]

end

end Uniruledness.AbelianCover

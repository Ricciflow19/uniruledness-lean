import Uniruledness.AbelianCover.FramedSphereNormalEmbedding
import Uniruledness.AbelianCover.SmoothChartTangentMetric

/-! The local coordinate immersion and orthonormal frame of the surgery sphere. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {I : Type u} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric :=
  ContMDiffRiemannianMetric (Model I) ∞ (I → ℝ) (TangentSpace (M := M) (Model I))

/-- The base parametrization expressed in a rescaled sphere chart and
the preferred ambient chart. -/
def framedSphereBaseCoordinateMap (s : Sphere E → M) (a : M) (p : Sphere E) : (Fin m → ℝ) → I → ℝ :=
  chartAt (I → ℝ) a ∘ s ∘ (surgeryCylinderSphereChart p).symm

omit [DecidableEq I] in
private theorem ambientChart_localDiffeomorph (a x : M) (hx : x ∈ (chartAt (I → ℝ) a).source) :
    IsLocalDiffeomorphAt (Model I) (Model I) ∞ (chartAt (I → ℝ) a) x := by
  let e := chartAt (I → ℝ) a
  let A : PartialDiffeomorph (Model I) (Model I) M (I → ℝ) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  exact A.isLocalDiffeomorphAt _ _ _ hx

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base coordinate map is smooth and its derivative is injective
whenever both chosen charts contain the point. -/
theorem FramedSphereNormalEmbedding.baseCoordinateMap_regular {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a : M) (p : Sphere E) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart p).target)
    (hy : S.embedding ((surgeryCylinderSphereChart (k := m) p).symm z) ∈ (chartAt (I → ℝ) a).source) :
    let b := framedSphereBaseCoordinateMap (m := m) (I := I) S.embedding a p
    ContDiffAt ℝ ∞ b z ∧ Function.Injective (fderiv ℝ b z) := by
  let C := (surgeryCylinderSphereChart (k := m) p).symm
  let A := chartAt (I → ℝ) a
  let b := framedSphereBaseCoordinateMap (m := m) (I := I) S.embedding a p
  let C' : PartialDiffeomorph 𝓘(ℝ, Fin m → ℝ) (𝓡 m) (Fin m → ℝ) (Sphere E) ∞ :=
    { toPartialEquiv := C.toPartialEquiv
      open_source := C.open_source
      open_target := C.open_target
      contMDiffOn_toFun := (surgeryCylinderSphereChart_smooth p).2
      contMDiffOn_invFun := (surgeryCylinderSphereChart_smooth p).1 }
  have hC : IsLocalDiffeomorphAt 𝓘(ℝ, Fin m → ℝ) (𝓡 m) ∞ C z := C'.isLocalDiffeomorphAt _ _ _ hz
  have hA : IsLocalDiffeomorphAt (Model I) (Model I) ∞ A (S.embedding (C z)) := ambientChart_localDiffeomorph a _ hy
  have hS := S.smooth (C z)
  have hSmooth := hA.contMDiffAt.comp z (hS.comp z hC.contMDiffAt)
  refine ⟨contMDiffAt_iff_contDiffAt.mp hSmooth, ?_⟩
  let LC : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := hC.mfderivToContinuousLinearEquiv (by simp)
  let LA : (I → ℝ) ≃L[ℝ] (I → ℝ) := hA.mfderivToContinuousLinearEquiv (by simp)
  let LS : EuclideanSpace ℝ (Fin m) →L[ℝ] (I → ℝ) := mfderiv (𝓡 m) (Model I) S.embedding (C z)
  have hLC : (LC : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) = mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 m) C z :=
    hC.mfderivToContinuousLinearEquiv_coe (by simp)
  have hLA : (LA : (I → ℝ) →L[ℝ] (I → ℝ)) = mfderiv (Model I) (Model I) A (S.embedding (C z)) :=
    hA.mfderivToContinuousLinearEquiv_coe (by simp)
  have hDb : fderiv ℝ b z = (LA : (I → ℝ) →L[ℝ] (I → ℝ)).comp (LS.comp (LC : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))) := by
    have hS' := hS.mdifferentiableAt (by simp)
    have hC' := hC.mdifferentiableAt (by simp)
    have hA' := hA.mdifferentiableAt (by simp)
    have hChain := (mfderiv_comp z hA' (hS'.comp z hC')).trans
      (congrArg (fun T : (Fin m → ℝ) →L[ℝ] (I → ℝ) => (mfderiv (Model I) (Model I) A (S.embedding (C z))).comp T)
        (mfderiv_comp z hS' hC'))
    change (mfderiv (Model (Fin m)) (Model I) b z : (Fin m → ℝ) →L[ℝ] _) = _ at hChain
    rw [hLC, hLA]
    exact (mfderiv_eq_fderiv (f := b) (x := z)).symm.trans hChain
  rw [hDb]
  exact LA.injective.comp ((S.immersion (C z)).comp LC.injective)

set_option maxHeartbeats 2200000 in
/-- Native orthonormality and perpendicularity are exactly the Gram
matrix conditions on the normal frame in local coordinates. -/
theorem FramedSphereNormalEmbedding.normalCoordinateFrame_gram {G : NativeMetric (I := I) (M := M)}
    (S : FramedSphereNormalEmbedding G E V m) (a : M) (p : Sphere E) (z : Fin m → ℝ)
    (hz : z ∈ (surgeryCylinderSphereChart p).target)
    (hy : S.embedding ((surgeryCylinderSphereChart (k := m) p).symm z) ∈ (chartAt (I → ℝ) a).source) :
    let b := framedSphereBaseCoordinateMap (m := m) (I := I) S.embedding a p
    let ν := framedSphereNormalCoordinateFrame (m := m) (I := I) S.embedding S.normal a p
    let g := riemannianPreferredChartMatrix G a
    (∀ v w : V, ν z v ⬝ᵥ (g (b z) *ᵥ ν z w) = ⟪v, w⟫_ℝ) ∧
      ∀ (v : V) (u : Fin m → ℝ), ν z v ⬝ᵥ (g (b z) *ᵥ fderiv ℝ b z u) = 0 := by
  intro b ν g
  let C := (surgeryCylinderSphereChart (k := m) p).symm
  let A := chartAt (I → ℝ) a
  let x := S.embedding (C z)
  let LA : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (Model I) (Model I) A x
  let LC : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) := mfderiv 𝓘(ℝ, Fin m → ℝ) (𝓡 m) C z
  let LS : EuclideanSpace ℝ (Fin m) →L[ℝ] (I → ℝ) := mfderiv (𝓡 m) (Model I) S.embedding (C z)
  have hMat := (riemannianMetricCoordinateMatrix_chartChange G x a x (mem_chart_source _ _) hy).symm
  have hPair (v w : I → ℝ) : G.inner x v w = (LA v) ⬝ᵥ (g (b z) *ᵥ LA w) :=
    riemannian_inner_eq_smoothChart_pair G A x hy (contMDiffOn_chart (I := Model I)) g hMat v w
  have hC : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) (𝓡 m) C z :=
    ((surgeryCylinderSphereChart_smooth p).2.contMDiffAt (C.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt (Model I) (Model I) A x := mdifferentiableAt_atlas (chart_mem_atlas _ _) hy
  have hS := (S.smooth (C z)).mdifferentiableAt (by simp)
  have hDb : fderiv ℝ b z = LA.comp (LS.comp LC) := by
    have h := (mfderiv_comp z hA (hS.comp z hC)).trans
      (congrArg (fun T : (Fin m → ℝ) →L[ℝ] (I → ℝ) => LA.comp T) (mfderiv_comp z hS hC))
    exact (mfderiv_eq_fderiv (f := b) (x := z)).symm.trans h
  constructor
  · intro v w
    exact (hPair (S.normal (C z) v) (S.normal (C z) w)).symm.trans (S.orthonormal (C z) v w)
  · intro v u
    rw [hDb]
    exact (hPair (S.normal (C z) v) (LS (LC u))).symm.trans (S.orthogonal (C z) v (LC u))

end

end Uniruledness.AbelianCover

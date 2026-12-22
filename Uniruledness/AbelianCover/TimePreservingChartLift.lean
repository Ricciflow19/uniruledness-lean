import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Push the constant time direction through a smooth chart that preserves time. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev TimeModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Model ℝ).prod (Model E)

/-- The constant unit time direction is a smooth tangent section on a product. -/
theorem constantTimeSection_contMDiff :
    ContMDiff (TimeModel F) ((TimeModel F).prod (Model (ℝ × F))) ∞
      (fun x : ℝ × P => (⟨x, (1, 0)⟩ : TangentBundle (TimeModel F) (ℝ × P))) := by
  have hR : ContMDiff (Model ℝ) ((Model ℝ).prod (Model ℝ)) ∞
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle (Model ℝ) ℝ)) := by
    intro t
    let Z := trivializationAt ℝ (TangentSpace (M := ℝ) (Model ℝ)) t
    let V (x : ℝ) : TangentSpace (Model ℝ) x := (1 : ℝ)
    have hZ := mem_baseSet_trivializationAt ℝ (TangentSpace (M := ℝ) (Model ℝ)) t
    apply (Bundle.Trivialization.contMDiffAt_section_iff (s := V) Z hZ).mpr
    apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => by
      change (Z ⟨y, V y⟩).2 = (1 : ℝ)
      rw [trivializationAt_model_space_apply]
  have hP : ContMDiff (Model F) ((Model F).prod (Model F)) ∞
      (fun x : P => (⟨x, 0⟩ : TangentBundle (Model F) P)) :=
    contMDiff_zeroSection ℝ (TangentSpace (M := P) (Model F))
  have hProd := (hR.comp contMDiff_fst).prodMk (hP.comp contMDiff_snd)
  exact (contMDiff_equivTangentBundleProd_symm (I := Model ℝ) (I' := Model F)).comp hProd

set_option maxHeartbeats 5800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On the image of a time-preserving smooth partial diffeomorphism,
the pushed time direction is a smooth vector field with unit time derivative. -/
theorem exists_timePreservingChartLift (T : OpenPartialHomeomorph (ℝ × P) (ℝ × M))
    (hT : ContMDiffOn (TimeModel F) (TimeModel E) ∞ T T.source)
    (hTi : ContMDiffOn (TimeModel E) (TimeModel F) ∞ T.symm T.target)
    (hTime : ∀ z ∈ T.source, (T z).1 = z.1) :
    ∃ W : ∀ y : ℝ × M, TangentSpace (TimeModel E) y,
      ContMDiffOn (TimeModel E) ((TimeModel E).prod (Model (ℝ × E))) ∞
        (fun y => TotalSpace.mk' (ℝ × E) y (W y)) T.target ∧
      (∀ y ∈ T.target, mfderiv (TimeModel E) (Model ℝ) Prod.fst y (W y) = (1 : ℝ)) ∧
      ∀ z ∈ T.source, W (T z) = mfderiv (TimeModel F) (TimeModel E) T z (1, 0) := by
  let W (y : ℝ × M) : TangentSpace (TimeModel E) y :=
    mfderiv (TimeModel F) (TimeModel E) T (T.symm y) (1, 0)
  have hSmooth (z : ℝ × P) (hz : z ∈ T.source) : ContMDiffAt (TimeModel F) (TimeModel E) ∞ T z :=
    hT.contMDiffAt (T.open_source.mem_nhds hz)
  have hInv (y : ℝ × M) (hy : y ∈ T.target) : ContMDiffAt (TimeModel E) (TimeModel F) ∞ T.symm y :=
    hTi.contMDiffAt (T.open_target.mem_nhds hy)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro y hy
    let v : TangentBundle (TimeModel F) (ℝ × P) := ⟨T.symm y, (1, 0)⟩
    have hLift := (hSmooth (T.symm y) (T.map_target hy)).contMDiffAt_tangentMap
      (X := v) (by simp : ∞ + 1 ≤ ∞)
    have hInput := (constantTimeSection_contMDiff (F := F) (P := P) (T.symm y)).comp y (hInv y hy)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hLift.comp y hInput).congr_of_eventuallyEq
    filter_upwards [T.open_target.eventually_mem hy] with z hz
    change TotalSpace.mk' (ℝ × E) z (W z) =
      TotalSpace.mk' (ℝ × E) (T (T.symm z))
        (mfderiv (TimeModel F) (TimeModel E) T (T.symm z) (1, 0))
    rw [T.right_inv hz]
    rfl
  · intro y hy
    let z := T.symm y
    have hz : z ∈ T.source := T.map_target hy
    have hEq : Prod.fst ∘ T =ᶠ[𝓝 z] (Prod.fst : ℝ × P → ℝ) :=
      (T.open_source.eventually_mem hz).mono fun w hw => hTime w hw
    have hC := mfderiv_comp z (mdifferentiableAt_fst (I := Model ℝ) (I' := Model E))
      ((hSmooth z hz).mdifferentiableAt (by simp))
    have hEval := congrArg (fun L : (ℝ × F) →L[ℝ] ℝ => L (1, 0)) hC
    change mfderiv (TimeModel F) (Model ℝ) (Prod.fst ∘ T) z (1, 0) =
      mfderiv (TimeModel E) (Model ℝ) Prod.fst (T z) (W y) at hEval
    rw [hEq.mfderiv_eq, T.right_inv hy, mfderiv_fst] at hEval
    exact hEval.symm
  · intro z hz
    change mfderiv (TimeModel F) (TimeModel E) T (T.symm (T z)) (1, 0) = _
    rw [T.left_inv hz]

end

end Uniruledness.AbelianCover

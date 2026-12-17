import Uniruledness.AbelianCover.QuadraticMorseHeightField
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Transfer the canonical tangent radial lift through a genuine Morse chart. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

private theorem quadraticHeightSection_contMDiffAt (z : F × H)
    (hz : z ∈ quadraticMorseNonzeroDirections F H) :
    ContMDiffAt (Model (F × H)) ((Model (F × H)).prod (Model (F × H))) ∞
      (fun y : F × H => (⟨y, quadraticMorseHeightField y⟩ : TangentBundle (Model (F × H)) (F × H))) z := by
  let E₀ := F × H
  let tr := trivializationAt E₀ (TangentSpace (M := E₀) (Model E₀)) z
  let W (y : E₀) : TangentSpace (Model E₀) y := quadraticMorseHeightField y
  have hTr := mem_baseSet_trivializationAt E₀ (TangentSpace (M := E₀) (Model E₀)) z
  apply (Bundle.Trivialization.contMDiffAt_section_iff (s := W) tr hTr).mpr
  have hS := (quadraticMorseHeightField_contDiffOn.contDiffAt
    ((quadraticMorseNonzeroDirections F H).isOpen.mem_nhds hz)).contMDiffAt
  refine hS.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro y
  change (tr ⟨y, W y⟩).2 = quadraticMorseHeightField y
  rw [trivializationAt_model_space_apply]

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- In a Morse chart the off-axis collar admits a smooth unit-height
lift tangent to the prescribed radial cut. -/
theorem exists_morseChart_tangentHeightLift (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f) (c : ℝ)
    (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model E) (Model (F × H)) ∞ e e.source)
    (hei : ContMDiffOn (Model (F × H)) (Model E) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x)) :
    let U := e.source ∩ e ⁻¹' quadraticMorseNonzeroDirections F H
    ∃ W : ∀ x : M, TangentSpace (Model E) x,
      ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y)) U ∧
      (∀ x ∈ U, mfderiv (Model E) (Model ℝ) f x (W x) = (1 : ℝ)) ∧
      (∀ x ∈ U, mfderiv (Model E) (Model ℝ) (quadraticMorseSquaredRadius ∘ e) x (W x) = (0 : ℝ)) ∧
      ∀ x ∈ U, W x =
        mfderiv (Model (F × H)) (Model E) e.symm (e x) (quadraticMorseHeightField (e x)) := by
  intro U
  let W (x : M) : TangentSpace (Model E) x :=
    mfderiv (Model (F × H)) (Model E) e.symm (e x) (quadraticMorseHeightField (e x))
  have hChart (x : M) (hx : x ∈ e.source) : ContMDiffAt (Model E) (Model (F × H)) ∞ e x :=
    he.contMDiffAt (e.open_source.mem_nhds hx)
  have hInv (z : F × H) (hz : z ∈ e.target) : ContMDiffAt (Model (F × H)) (Model E) ∞ e.symm z :=
    hei.contMDiffAt (e.open_target.mem_nhds hz)
  have hSm : ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y)) U := by
    intro x hx
    have hS := quadraticHeightSection_contMDiffAt (e x) hx.2
    have hI := (hInv (e x) (e.map_source hx.1)).contMDiffAt_tangentMap (X :=
      (TotalSpace.mk' (F × H) (e x) (quadraticMorseHeightField (e x)) :
        TangentBundle (Model (F × H)) (F × H))) (by simp : ∞ + 1 ≤ ∞)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hI.comp x (hS.comp x (hChart x hx.1))).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem hx.1] with y hy
    change TotalSpace.mk' E y (W y) = TotalSpace.mk' E (e.symm (e y))
      (mfderiv (Model (F × H)) (Model E) e.symm (e y) (quadraticMorseHeightField (e y)))
    rw [e.left_inv hy]
    rfl
  have hPush (x : M) (hx : x ∈ U) :
      (mfderiv (Model E) (Model (F × H)) e x : E →L[ℝ] F × H) (W x) = quadraticMorseHeightField (e x) := by
    have hdx := e.map_source hx.1
    have hh := (hChart x hx.1).mdifferentiableAt (by simp)
    have hk := (hInv (e x) hdx).mdifferentiableAt (by simp)
    have h := mfderiv_comp (e x) (e.left_inv hx.1 |>.symm ▸ hh) hk
    have hEq : ((e : M → F × H) ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
      (e.open_target.eventually_mem hdx).mono fun z hz => e.right_inv hz
    rw [hEq.mfderiv_eq, mfderiv_id] at h
    have heval := congrArg (fun D : (F × H) →L[ℝ] F × H => D (quadraticMorseHeightField (e x))) h.symm
    change (mfderiv (Model E) (Model (F × H)) e (e.symm (e x)) : E →L[ℝ] F × H) (W x) =
      quadraticMorseHeightField (e x) at heval
    rwa [e.left_inv hx.1] at heval
  have hUnit (x : M) (hx : x ∈ U) : mfderiv (Model E) (Model ℝ) f x (W x) = (1 : ℝ) := by
    let q := e x
    have hq : q ∈ e.target := e.map_source hx.1
    have hEq : f ∘ e.symm =ᶠ[𝓝 q] fun z => c + quadraticMorseFunction z :=
      (e.open_target.eventually_mem hq).mono fun z hz => by
        change f (e.symm z) = _
        rw [hHeight (e.symm z) (e.map_target hz), e.right_inv hz]
    have hD := mfderiv_comp q ((hf (e.symm q)).mdifferentiableAt (by simp)) ((hInv q hq).mdifferentiableAt (by simp))
    have hEval := congrArg (fun D : (F × H) →L[ℝ] ℝ => D (quadraticMorseHeightField q)) hD
    change mfderiv (Model (F × H)) (Model ℝ) (f ∘ e.symm) q (quadraticMorseHeightField q) =
      mfderiv (Model E) (Model ℝ) f (e.symm q) (W x) at hEval
    rw [e.left_inv hx.1] at hEval
    have hF : fderiv ℝ (c + quadraticMorseFunction ·) q = fderiv ℝ quadraticMorseFunction q := by
      have h : DifferentiableAt ℝ quadraticMorseFunction q :=
        (((contDiff_norm_sq ℝ (E := H)).comp contDiff_snd).sub
          ((contDiff_norm_sq ℝ (E := F)).comp contDiff_fst) :
            ContDiff ℝ 1 (fun z : F × H => ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2)).differentiable one_ne_zero q
      exact (h.hasFDerivAt.const_add c).fderiv
    rw [mfderiv_eq_fderiv, hEq.fderiv_eq, hF] at hEval
    change fderiv ℝ quadraticMorseFunction q (quadraticMorseHeightField q) =
      mfderiv (Model E) (Model ℝ) f x (W x) at hEval
    exact hEval.symm.trans (quadraticMorseHeightField_derivatives q hx.2).1
  refine ⟨W, hSm, hUnit, ?_, fun _ _ => rfl⟩
  intro x hx
  have hR : DifferentiableAt ℝ quadraticMorseSquaredRadius (e x) :=
    (((contDiff_norm_sq ℝ (E := F)).comp contDiff_fst).add
      ((contDiff_norm_sq ℝ (E := H)).comp contDiff_snd) :
        ContDiff ℝ 1 (fun z : F × H => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)).differentiable one_ne_zero _
  have hChain := mfderiv_comp x hR.mdifferentiableAt ((hChart x hx.1).mdifferentiableAt (by simp))
  have hEval := congrArg (fun D : E →L[ℝ] ℝ => D (W x)) hChain
  change mfderiv (Model E) (Model ℝ) (quadraticMorseSquaredRadius ∘ e) x (W x) =
    mfderiv (Model (F × H)) (Model ℝ) quadraticMorseSquaredRadius (e x)
      (mfderiv (Model E) (Model (F × H)) e x (W x)) at hEval
  rw [hPush x hx, mfderiv_eq_fderiv] at hEval
  change mfderiv (Model E) (Model ℝ) (quadraticMorseSquaredRadius ∘ e) x (W x) =
    fderiv ℝ quadraticMorseSquaredRadius (e x) (quadraticMorseHeightField (e x)) at hEval
  exact hEval.trans (quadraticMorseHeightField_derivatives (e x) hx.2).2

end

end Uniruledness.AbelianCover

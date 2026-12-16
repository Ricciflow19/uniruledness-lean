import Uniruledness.AbelianCover.ManifoldLocalInverse

/-! A time-preserving map that is the identity on one time slice
is a local diffeomorphism there. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev TimeModel (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (J ℝ).prod (J F)

set_option maxHeartbeats 4200000 in
/-- The first coordinate and the derivative on the fixed slice
determine an invertible block-triangular derivative. -/
theorem isLocalDiffeomorphAt_timePreserving_of_fixed_slice
    (G : ℝ × P → ℝ × P) {U : Set (ℝ × P)} (hU : IsOpen U)
    (hG : ContMDiffOn (TimeModel E) (TimeModel E) ∞ G U)
    {t : ℝ} {p : P} (hx : (t, p) ∈ U)
    (hTime : ∀ x ∈ U, (G x).1 = x.1)
    (hSlice : (fun q : P => G (t, q)) =ᶠ[𝓝 p] (fun q => (t, q))) :
    IsLocalDiffeomorphAt (TimeModel E) (TimeModel E) ∞ G (t, p) := by
  let D : (ℝ × E) →L[ℝ] (ℝ × E) := mfderiv (TimeModel E) (TimeModel E) G (t, p)
  have hGS := hG.contMDiffAt (hU.mem_nhds hx)
  have hGD := hGS.mdifferentiableAt (by simp)
  have hTimeEq : (Prod.fst : ℝ × P → ℝ) ∘ G =ᶠ[𝓝 (t, p)] Prod.fst :=
    (hU.eventually_mem hx).mono hTime
  have hRow : (ContinuousLinearMap.fst ℝ ℝ E).comp D = ContinuousLinearMap.fst ℝ ℝ E := by
    have h := mfderiv_comp (t, p) (mdifferentiableAt_fst (I := J ℝ) (I' := J E)) hGD
    rw [hTimeEq.mfderiv_eq, mfderiv_fst, mfderiv_fst] at h
    exact h.symm
  let i (q : P) := (t, q)
  have hi : MDifferentiableAt (J E) (TimeModel E) i p :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hI : mfderiv (J E) (TimeModel E) i p = (ContinuousLinearMap.inr ℝ ℝ E) := by
    rw [show i = (fun q : P => ((fun _ => t) q, id q)) from rfl,
      mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    rfl
  have hCol : D.comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.inr ℝ ℝ E := by
    have hGEq : G ∘ i =ᶠ[𝓝 p] i := hSlice
    have h := mfderiv_comp p hGD hi
    rw [hGEq.mfderiv_eq, hI] at h
    exact h.symm
  have hInj : Injective D := by
    intro v w hvw
    let u := v - w
    have hu : D u = 0 := by rw [show u = v - w from rfl, map_sub, hvw, sub_self]
    have hu₁ : u.1 = 0 := (DFunLike.congr_fun hRow u).symm.trans (congrArg Prod.fst hu)
    have he : (0, u.2) = u := Prod.ext hu₁.symm rfl
    have hD := DFunLike.congr_fun hCol u.2
    have hD' : D u = (0, u.2) := by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, he] using hD
    exact sub_eq_zero.mp (show u = 0 from he.symm.trans (hD'.symm.trans hu))
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := D.toLinearMap)).mp hInj
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv
  let : ChartedSpace (ℝ × E) (ℝ × P) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ E) (ℝ × P))
  have hModel : J (ℝ × E) = TimeModel E := modelWithCornersSelf_prod
  have hMan : IsManifold (J (ℝ × E)) ∞ (ℝ × P) := by
    rw [hModel]
    exact IsManifold.prod ℝ P
  let := hMan
  have hG' : ContMDiffOn (J (ℝ × E)) (J (ℝ × E)) ∞ G U := by
    rw [hModel]
    exact hG
  have hL : (L : (ℝ × E) →L[ℝ] (ℝ × E)) = mfderiv (J (ℝ × E)) (J (ℝ × E)) G (t, p) := by
    rw [hModel]
    rfl
  simpa only [hModel] using isLocalDiffeomorphAt_of_smooth_invertible G (t, p) hU hx hG' ⟨L, hL⟩

end

end Uniruledness.AbelianCover

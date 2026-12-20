import Uniruledness.AbelianCover.CompactNormalTube
import Uniruledness.AbelianCover.ManifoldLocalInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! A uniformly small vertical derivative makes a
height-preserving perturbation globally invertible. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold NNReal Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem bijective_add_of_lipschitzWith_lt_one [CompleteSpace V] {K : ℝ≥0} {u : V → V}
    (hK : K < 1) (hu : LipschitzWith K u) : Bijective (fun w => w + u w) := by
  constructor
  · intro v w he
    have h : v - w = u w - u v := by
      have he' : v + u v = w + u w := he
      rw [sub_eq_sub_iff_add_eq_add, add_comm (u w) w]
      exact he'
    have hDist : ‖v - w‖ ≤ K * ‖v - w‖ := by
      have hLip := hu.dist_le_mul w v
      rw [dist_eq_norm, dist_comm w v, dist_eq_norm] at hLip
      simpa only [← h] using hLip
    have hK' : (K : ℝ) < 1 := hK
    have hZero : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hZero)
  · intro y
    let F (w : V) := y - u w
    have hF : ContractingWith K F := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
      change dist (y - u v) (y - u w) ≤ K * dist v w
      rw [dist_sub_left]
      exact hu.dist_le_mul v w
    let x := hF.fixedPoint F
    have hx : y - u x = x := hF.fixedPoint_isFixedPt
    exact ⟨x, by simpa [add_comm] using (sub_eq_iff_eq_add.mp hx).symm⟩

/-- A near-identity map preserves a linear subspace in both directions
as soon as its displacement takes that subspace into itself. -/
theorem add_mem_submodule_iff_of_small_displacement {K : ℝ≥0} {u : V → V}
    (hK : K < 1) (hu : LipschitzWith K u) (L : Submodule ℝ V)
    (hL : ∀ v ∈ L, u v ∈ L) (v : V) : v + u v ∈ L ↔ v ∈ L := by
  let U (w : L) : L := ⟨u w, hL w w.property⟩
  have hU : LipschitzWith K U := LipschitzWith.of_dist_le_mul fun x y => hu.dist_le_mul x y
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := (bijective_add_of_lipschitzWith_lt_one hK hU).2 ⟨v + u v, hv⟩
    have he : x.val + u x.val = v + u v := congrArg Subtype.val hx
    have hv' := (bijective_add_of_lipschitzWith_lt_one hK hu).1 he
    exact hv' ▸ x.property
  · intro hv
    exact L.add_mem hv (hL v hv)

set_option maxHeartbeats 6000000 in
/-- If every vertical differential of the displacement has norm
uniformly below one, the perturbation is an invertible smooth map
on the entire height product. -/
theorem exists_small_vertical_diffeomorphism
    (u : ℝ × V → V) (hu : ContDiff ℝ ∞ u) {K : ℝ≥0} (hK : K < 1)
    (hBound : ∀ t w, ‖fderiv ℝ (fun z : V => u (t, z)) w‖₊ ≤ K) :
    ∃ T : OpenPartialHomeomorph (ℝ × V) (ℝ × V),
      T.source = univ ∧ T.target = univ ∧
      ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ T ∧ ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ T.symm ∧
      ∀ z, T z = (z.1, z.2 + u z) := by
  let G (z : ℝ × V) := (z.1, z.2 + u z)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_snd.add hu)
  have hFiber (t : ℝ) : Bijective (fun w : V => w + u (t, w)) :=
    bijective_add_of_lipschitzWith_lt_one hK
      (lipschitzWith_of_nnNorm_fderiv_le
        (hu.comp (contDiff_const.prodMk contDiff_id) |>.differentiable (by simp)) (hBound t))
  have hGI : Injective G := by
    rintro ⟨t, v⟩ ⟨s, w⟩ h
    have hs : t = s := congrArg Prod.fst h
    subst s
    exact Prod.ext rfl ((hFiber t).1 (congrArg Prod.snd h))
  have hGS : Surjective G := by
    rintro ⟨t, w⟩
    obtain ⟨v, hv⟩ := (hFiber t).2 w
    exact ⟨(t, v), Prod.ext rfl hv⟩
  have hLocal : IsLocalDiffeomorphOn (J (ℝ × V)) (J (ℝ × V)) ∞ G univ := by
    rintro ⟨⟨t, w⟩, _⟩
    let D := fderiv ℝ G (t, w)
    let B := fderiv ℝ (fun v : V => u (t, v)) w
    have hU := (hu.differentiable (by simp) (t, w)).hasFDerivAt
    have hAt := hasFDerivAt_fst (p := (t, w)) |>.prodMk
      ((hasFDerivAt_snd (p := (t, w))).add hU)
    have hD₁ (z : ℝ × V) : (D z).1 = z.1 := by
      rw [show D = _ from hAt.fderiv]
      rfl
    have hD₂ (v : V) : (D (0, v)).2 = v + B v := by
      have hInc : HasFDerivAt (fun z : V => (t, z)) (ContinuousLinearMap.inr ℝ ℝ V) w :=
        ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      have hUComp := hU.comp w hInc
      have hB : B = (fderiv ℝ u (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ V) := hUComp.fderiv
      rw [show D = _ from hAt.fderiv, hB]
      rfl
    have hInjD : Injective D := by
      apply (injective_iff_map_eq_zero D).2
      rintro ⟨s, v⟩ hv
      have hs : s = 0 := (hD₁ (s, v)).symm.trans (congrArg Prod.fst hv)
      subst s
      have hV : v + B v = 0 := (hD₂ v).symm.trans (congrArg Prod.snd hv)
      have hvNorm : ‖B v‖ ≤ (K : ℝ) * ‖v‖ :=
        (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hBound t w) (norm_nonneg _))
      have he : B v = -v := eq_neg_of_add_eq_zero_right hV
      rw [he, norm_neg] at hvNorm
      have hK' : (K : ℝ) < 1 := hK
      have hv₀ : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
      exact Prod.ext rfl hv₀
    let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hInjD, LinearMap.injective_iff_surjective.mp hInjD⟩).toContinuousLinearEquiv
    exact isLocalDiffeomorphAt_of_smooth_invertible G (t, w) isOpen_univ (mem_univ _)
      hG.contMDiff.contMDiffOn ⟨A, by rw [mfderiv_eq_fderiv]; rfl⟩
  obtain ⟨T, hS, hT, hEq, hTs, hTi⟩ :=
    exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn (J (ℝ × V)) (J (ℝ × V))
      isOpen_univ hGI.injOn hLocal
  have hAll : T.target = univ := hT.trans (by rw [image_univ, hGS.range_eq])
  exact ⟨T, hS, hAll, contMDiffOn_univ.mp (hS ▸ hTs), contMDiffOn_univ.mp (hAll ▸ hTi), congrFun hEq⟩

end

end Uniruledness.AbelianCover

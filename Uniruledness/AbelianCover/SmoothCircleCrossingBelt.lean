import Uniruledness.AbelianCover.EmbeddedCircleCrossingBelt
import Uniruledness.AbelianCover.SmoothBeltDiameterParameter
import Uniruledness.AbelianCover.SmoothPeriodicManifoldMap

/-! Reparametrizing the diameter matches the linear
germs of the return arc and makes the embedded circle smooth. -/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y]

private abbrev R := 𝓘(ℝ, ℝ)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

omit [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] in
omit [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] in
private theorem smooth_immersive_of_matching_parameter
    {f g : ℝ → Y} {s : ℝ → ℝ} {t : ℝ}
    (hs : ContDiffAt ℝ ∞ s t) (hDer : deriv s t ≠ 0)
    (hg : ContMDiffAt R (J F) ∞ g (s t))
    (hImm : Injective (mfderiv R (J F) g (s t)))
    (hEq : f =ᶠ[𝓝 t] g ∘ s) :
    ContMDiffAt R (J F) ∞ f t ∧ Injective (mfderiv R (J F) f t) := by
  have hD := hs.differentiableAt (by simp)
  have hI : Injective (mfderiv R R s t) := by
    rw [mfderiv_eq_fderiv, hD.hasDerivAt.hasFDerivAt.fderiv]
    change Injective ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv s t))
    intro x y he
    change x * deriv s t = y * deriv s t at he
    exact mul_right_cancel₀ hDer he
  refine ⟨(hg.comp t hs.contMDiffAt).congr_of_eventuallyEq hEq, ?_⟩
  rw [hEq.mfderiv_eq, mfderiv_comp t (hg.mdifferentiableAt (by simp)) hD.mdifferentiableAt]
  exact hImm.comp hI

set_option maxHeartbeats 12000000 in
/-- A periodic real parametrization of the embedded
belt-crossing circle that is smooth across both joins. -/
theorem exists_smooth_periodic_circle_crossing_belt_of_return_arc
    {r : ℝ} (hr : 0 < r) (axis g : ℝ → Y) (B : Set Y)
    (hAxisSm : ContMDiffOn R (J F) ∞ axis (Ioo (-r) r))
    (hAxisImm : ∀ t ∈ Ioo (-r) r, Injective (mfderiv R (J F) axis t))
    (hAxisI : InjOn axis (Icc (-r / 2) (r / 2)))
    (hAxisB : ∀ x ∈ Icc (-r / 2) (r / 2), axis x ∈ B ↔ x = 0)
    (hReturnSm : ContMDiffOn R (J F) ∞ g (Icc (1 / 4 : ℝ) (7 / 8)))
    (hReturnImm : ∀ t ∈ Icc (1 / 4 : ℝ) (7 / 8), Injective (mfderiv R (J F) g t))
    (hReturnI : InjOn g (Icc (1 / 4 : ℝ) (7 / 8)))
    (hReturnB : MapsTo g (Icc (1 / 4 : ℝ) (7 / 8)) Bᶜ)
    (hLeft : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 8), g t = axis (2 * r * t))
    (hRight : ∀ t ∈ Icc (13 / 16 : ℝ) (7 / 8), g t = axis (4 * r * (t - 1)))
    (hDisj : Disjoint (g '' Ioo (1 / 4 : ℝ) (7 / 8)) (axis '' Icc (-r / 2) (r / 2))) :
    ∃ loop : C(AddCircle (1 : ℝ), Y), IsClosedEmbedding loop ∧
      (∃ lift : ℝ → Y, ContMDiff R (J F) ∞ lift ∧ Periodic lift 1 ∧
        (∀ t, Injective (mfderiv R (J F) lift t)) ∧
        (∀ t : I, loop (unitIntervalCircle t) = lift t.val) ∧
        ∃ t₀ : ℝ, ∃ θ₀ : ℝ → ℝ, θ₀ t₀ = 0 ∧ ContDiff ℝ ∞ θ₀ ∧ 0 < deriv θ₀ t₀ ∧
          lift =ᶠ[𝓝 t₀] axis ∘ θ₀) ∧
      ∃ z : AddCircle (1 : ℝ), ∀ a : AddCircle (1 : ℝ), loop a ∈ B ↔ a = z := by
  obtain ⟨θ, hθSm, hθMono, hθDer, hθL, hθR⟩ := exists_smooth_belt_diameter_parameter hr
  let v (t : ℝ) := t - 1 / 8
  let α (t : ℝ) := 2 * r * (t - 1 / 8)
  let β (t : ℝ) := 4 * r * (t - 9 / 8)
  let f (t : ℝ) := if t ≤ 3 / 8 then axis (θ t) else if t ≤ 1 then g (v t) else axis (β t)
  have hZero : θ 0 = -r / 2 := by rw [hθL _ (by norm_num)]; ring
  have hMid : θ (3 / 8) = r / 2 := by rw [hθR _ (by norm_num)]; ring
  have hθRange (t : ℝ) (ht : t ∈ Icc 0 (3 / 8)) : θ t ∈ Icc (-r / 2) (r / 2) :=
    ⟨hZero.symm.trans_le (hθMono.monotone ht.1), (hθMono.monotone ht.2).trans_eq hMid⟩
  have vSm : ContDiff ℝ ∞ v := contDiff_id.sub contDiff_const
  have αSm : ContDiff ℝ ∞ α := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have βSm : ContDiff ℝ ∞ β := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have vDer (t : ℝ) : deriv v t = 1 := by
    have h : HasDerivAt v 1 t := by simpa only [id_eq] using (hasDerivAt_id t).sub_const (1 / 8)
    exact h.deriv
  have αDer (t : ℝ) : deriv α t = 2 * r := by
    have h := (((hasDerivAt_id t).sub_const (1 / 8)).const_mul (2 * r)).deriv
    change deriv α t = 2 * r * 1 at h
    simpa only [mul_one] using h
  have βDer (t : ℝ) : deriv β t = 4 * r := by
    have h := (((hasDerivAt_id t).sub_const (9 / 8)).const_mul (4 * r)).deriv
    change deriv β t = 4 * r * 1 at h
    simpa only [mul_one] using h
  have hJoin : EqOn f (axis ∘ α) (Ioo (1 / 4 : ℝ) (1 / 2)) := by
    intro t ht
    change (if t ≤ 3 / 8 then axis (θ t) else if t ≤ 1 then g (v t) else axis (β t)) = axis (α t)
    by_cases hm : t ≤ 3 / 8
    · rw [ite_eq_left hm, hθR _ (by linarith [ht.1])]
    · rw [ite_eq_right hm, ite_eq_left (by linarith [ht.2])]
      exact hLeft _ ⟨by dsimp [v]; linarith [not_le.mp hm], by dsimp [v]; linarith [ht.2]⟩
  have hEndJoin : EqOn f (axis ∘ β) (Ioo (15 / 16 : ℝ) (17 / 16)) := by
    intro t ht
    change (if t ≤ 3 / 8 then axis (θ t) else if t ≤ 1 then g (v t) else axis (β t)) = axis (β t)
    rw [ite_eq_right (by linarith [ht.1] : ¬ t ≤ 3 / 8)]
    by_cases hm : t ≤ 1
    · rw [ite_eq_left hm, hRight _ ⟨by dsimp [v]; linarith [ht.1], by dsimp [v]; linarith⟩]
      congr 1
      dsimp [v, β]
      ring
    · rw [ite_eq_right hm]
  let ε := (1 / 64 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  have hε₁ : ε < 1 := by norm_num [ε]
  have hSmoothImm (t : ℝ) (ht : t ∈ Ioo (-ε) (1 + ε)) :
      ContMDiffAt R (J F) ∞ f t ∧ Injective (mfderiv R (J F) f t) := by
    by_cases hl : t < 3 / 8
    · have hLower : -r < θ (-ε) := by
        rw [hθL _ (by norm_num [ε])]
        norm_num [ε]
        linarith
      have hRange : θ t ∈ Ioo (-r) r :=
        ⟨hLower.trans (hθMono ht.1), (hθMono hl).trans_le (hMid.trans_le (by linarith))⟩
      apply smooth_immersive_of_matching_parameter (hθSm.contDiffAt) (hθDer t).ne'
        (hAxisSm.contMDiffAt (isOpen_Ioo.mem_nhds hRange)) (hAxisImm _ hRange)
      filter_upwards [isOpen_Iio.eventually_mem hl] with x hx
      have hx' : x < 3 / 8 := hx
      exact ite_eq_left hx'.le
    · by_cases he : t = 3 / 8
      · subst t
        have hRange : α (3 / 8) ∈ Ioo (-r) r := by
          change 2 * r * (3 / 8 - 1 / 8) ∈ Ioo (-r) r
          constructor <;> nlinarith
        exact smooth_immersive_of_matching_parameter αSm.contDiffAt
          (by rw [αDer]; exact mul_ne_zero (by norm_num) hr.ne')
          (hAxisSm.contMDiffAt (isOpen_Ioo.mem_nhds hRange)) (hAxisImm _ hRange)
          ((isOpen_Ioo.eventually_mem (show (3 / 8 : ℝ) ∈ Ioo (1 / 4) (1 / 2) by norm_num)).mono
            fun _ hx => hJoin hx)
      · have hgt : 3 / 8 < t := lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm he)
        by_cases hu : t < 1
        · have hRange : v t ∈ Ioo (1 / 4) (7 / 8) := by dsimp [v]; exact ⟨by linarith, by linarith⟩
          apply smooth_immersive_of_matching_parameter vSm.contDiffAt
            (by rw [vDer]; exact one_ne_zero)
            (hReturnSm.contMDiffAt (mem_of_superset (isOpen_Ioo.mem_nhds hRange) Ioo_subset_Icc_self))
            (hReturnImm _ (Ioo_subset_Icc_self hRange))
          filter_upwards [isOpen_Ioo.eventually_mem (show t ∈ Ioo (3 / 8 : ℝ) 1 from ⟨hgt, hu⟩)] with x hx
          change (if x ≤ 3 / 8 then axis (θ x) else if x ≤ 1 then g (v x) else axis (β x)) = g (v x)
          rw [ite_eq_right hx.1.not_ge, ite_eq_left hx.2.le]
        · have htUpper : t < 1 + (1 / 64 : ℝ) := ht.2
          have htWin : t ∈ Ioo (15 / 16 : ℝ) (17 / 16) :=
            ⟨by linarith [le_of_not_gt hu], by linarith⟩
          have hRange : β t ∈ Ioo (-r) r := by
            change 4 * r * (t - 9 / 8) ∈ Ioo (-r) r
            constructor
            · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_gt hu))]
            · nlinarith [mul_pos hr (sub_pos.mpr htWin.2)]
          exact smooth_immersive_of_matching_parameter βSm.contDiffAt
            (by rw [βDer]; exact mul_ne_zero (by norm_num) hr.ne')
            (hAxisSm.contMDiffAt (isOpen_Ioo.mem_nhds hRange)) (hAxisImm _ hRange)
            ((isOpen_Ioo.eventually_mem htWin).mono fun _ hx => hEndJoin hx)
  have hSmooth : ContMDiffOn R (J F) ∞ f (Ioo (-ε) (1 + ε)) :=
    fun t ht => (hSmoothImm t ht).1.contMDiffWithinAt
  have hMatch (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : f (t + 1) = f t := by
    have hLow : -(1 / 64 : ℝ) < t := ht.1
    have hHigh : t < (1 / 64 : ℝ) := ht.2
    have hWin : t + 1 ∈ Ioo (15 / 16 : ℝ) (17 / 16) :=
      ⟨by linarith, by linarith⟩
    have hSmall : t ≤ 3 / 32 := by linarith
    rw [hEndJoin hWin]
    change axis (4 * r * (t + 1 - 9 / 8)) = f t
    rw [show f t = axis (θ t) from ite_eq_left (hSmall.trans (by norm_num)), hθL _ hSmall]
    congr 1
    ring
  let g₁ : C(I, Y) := ⟨fun t => f t.val,
    hSmooth.continuousOn.comp_continuous continuous_subtype_val
      (fun t => ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)⟩
  have hEndpoints : g₁ 0 = g₁ 1 := by
    change f 0 = f 1
    simpa only [zero_add] using (hMatch 0 ⟨neg_lt_zero.mpr hε, hε⟩).symm
  obtain ⟨loop, hLoop⟩ := exists_circle_map_of_periodic_interval g₁ hEndpoints
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hEval (t : I) : loop (unitIntervalCircle t) = f t.val :=
    congrArg (fun F : C(I, Y) => F t) hLoop
  have hRep (a : AddCircle (1 : ℝ)) : ∃ t : I, t.val < 1 ∧ unitIntervalCircle t = a := by
    let t := AddCircle.equivIco (1 : ℝ) 0 a
    exact ⟨⟨t.val, t.property.1, by simpa using t.property.2.le⟩, by simpa using t.property.2,
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply a⟩
  have hAfter (t : ℝ) (ht : t ∈ Ioo (3 / 8) 1) : v t ∈ Ioo (1 / 4) (7 / 8) :=
    ⟨by dsimp [v]; linarith [ht.1], by dsimp [v]; linarith [ht.2]⟩
  have hfI : InjOn f (Ico 0 1) := by
    intro s hs t ht he
    dsimp [f] at he
    have hS : s ≤ 1 := hs.2.le
    have hT : t ≤ 1 := ht.2.le
    simp only [ite_eq_left hS, ite_eq_left hT] at he
    split_ifs at he with h₁ h₂ h₃
    · exact hθMono.injective (hAxisI (hθRange s ⟨hs.1, h₁⟩) (hθRange t ⟨ht.1, h₂⟩) he)
    · exact False.elim (Set.disjoint_left.mp hDisj
        (mem_image_of_mem g (hAfter t ⟨lt_of_not_ge h₂, ht.2⟩))
        ⟨θ s, hθRange s ⟨hs.1, h₁⟩, he⟩)
    · exact False.elim (Set.disjoint_left.mp hDisj
        (mem_image_of_mem g (hAfter s ⟨lt_of_not_ge h₁, hs.2⟩))
        ⟨θ t, hθRange t ⟨ht.1, h₃⟩, he.symm⟩)
    · have he' := hReturnI (Ioo_subset_Icc_self (hAfter s ⟨lt_of_not_ge h₁, hs.2⟩))
        (Ioo_subset_Icc_self (hAfter t ⟨lt_of_not_ge h₃, ht.2⟩)) he
      exact sub_left_inj.mp he'
  have hLI : Injective loop := by
    intro a b he
    obtain ⟨s, hs, rfl⟩ := hRep a
    obtain ⟨t, ht, rfl⟩ := hRep b
    rw [hEval, hEval] at he
    exact congrArg unitIntervalCircle (Subtype.ext (hfI ⟨s.property.1, hs⟩ ⟨t.property.1, ht⟩ he))
  obtain ⟨cross, hCross, hCross₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 8)
    hθSm.continuous.continuousOn (show (0 : ℝ) ∈ Icc (θ 0) (θ (3 / 8)) by
      rw [hZero, hMid]
      constructor <;> linarith)
  have hCrossOpen : cross ∈ Ioo (0 : ℝ) (3 / 8) := by
    refine ⟨hCross.1.lt_of_ne ?_, hCross.2.lt_of_ne ?_⟩
    · intro h
      have hh := (congrArg θ h).trans hCross₀
      linarith
    · intro h
      have hh := (congrArg θ h).symm.trans hCross₀
      linarith
  refine ⟨loop, loop.continuous.isClosedEmbedding hLI, ?_, ?_⟩
  · refine ⟨fun x => f (Int.fract x),
      contMDiff_periodic_extension_of_matching_germs f hε hε₁ hSmooth hMatch, ?_, ?_, ?_, ?_⟩
    · intro x
      exact congrArg f (by simpa only [Int.cast_one] using Int.fract_add_intCast x 1)
    · exact injective_mfderiv_periodic_extension_of_matching_germs f hε hε₁ hSmooth
        (fun t ht => (hSmoothImm t ht).2) hMatch
    · intro t
      rw [hEval]
      change f t.val = f (Int.fract t.val)
      by_cases h : t.val < 1
      · have hFloor : ⌊t.val⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using
          (show t.val ∈ Ico (0 : ℝ) 1 from ⟨t.property.1, h⟩))
        rw [Int.fract, hFloor, Int.cast_zero, sub_zero]
      · have ht : t.val = 1 := le_antisymm t.property.2 (le_of_not_gt h)
        rw [ht, show Int.fract (1 : ℝ) = 0 by norm_num [Int.fract]]
        exact hEndpoints.symm
    · refine ⟨cross, θ, hCross₀, hθSm, hθDer cross, ?_⟩
      filter_upwards [isOpen_Ioo.eventually_mem hCrossOpen] with x hx
      have hFloor : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by
        simpa using (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1.le, hx.2.trans (by norm_num)⟩))
      change f (x - (⌊x⌋ : ℝ)) = axis (θ x)
      rw [hFloor, Int.cast_zero, sub_zero]
      exact ite_eq_left hx.2.le
  · let t₀ : I := ⟨cross, hCross.1, hCross.2.trans (by norm_num)⟩
    refine ⟨unitIntervalCircle t₀, fun a => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hRep a
    rw [hEval]
    constructor
    · intro hB
      by_cases hBefore : u.val ≤ 3 / 8
      · have hθu := (hAxisB _ (hθRange _ ⟨u.property.1, hBefore⟩)).mp
          (show axis (θ u.val) ∈ B from (ite_eq_left hBefore : f u.val = _ ) ▸ hB)
        exact congrArg unitIntervalCircle (Subtype.ext (hθMono.injective (hθu.trans hCross₀.symm)))
      · have he' : f u.val = g (v u.val) := by simp [f, hBefore, hu.le]
        exact False.elim (hReturnB (Ioo_subset_Icc_self (hAfter _ ⟨lt_of_not_ge hBefore, hu⟩))
          (he' ▸ hB))
    · intro h
      have hf : f u.val = f cross := (hEval u).symm.trans ((congrArg loop h).trans (hEval t₀))
      rw [hf, show f cross = axis (θ cross) from ite_eq_left hCross.2]
      exact (hAxisB _ (hθRange cross hCross)).mpr hCross₀

end

end Uniruledness.AbelianCover

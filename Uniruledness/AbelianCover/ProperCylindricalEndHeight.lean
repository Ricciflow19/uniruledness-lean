import Uniruledness.AbelianCover.MorseHeightCompactCriticalRegion
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! On a smooth cylindrical end, the end height is zero near the
neck and agrees with the cylinder coordinate sufficiently far out. -/

namespace Uniruledness.AbelianCover

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)
private def positiveTime : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
variable {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P]

/-- A smooth positive-time cylinder in a manifold, with closed
tails above every positive time. -/
structure ProperCylindricalEnd (I : ModelWithCorners ℝ E H) (P M : Type)
    [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace (V (d + 1)) M] where
  region : Opens M
  identify : (P × positiveTime) ≃ₘ^∞⟮I.prod R, J (d + 1)⟯ region
  closed_tail : ∀ r : ℝ, 0 < r →
    IsClosed (Subtype.val '' {x : region | r ≤ (identify.symm x).2.val} : Set M)

namespace ProperCylindricalEnd

variable {I : ModelWithCorners ℝ E H} (C : ProperCylindricalEnd (d := d) I P M)

/-- The positive real coordinate of a point in the cylinder. -/
def time (x : C.region) : ℝ := (C.identify.symm x).2.val

/-- The part of an end at times strictly greater than the threshold. -/
def openTail (t : ℝ) : Set M := Subtype.val '' (C.time ⁻¹' Ioi t)

/-- The part of an end at times at least the threshold. -/
def closedTail (t : ℝ) : Set M := Subtype.val '' (C.time ⁻¹' Ici t)

/-- The time coordinate is smooth in the cylinder. -/
theorem contMDiff_time : ContMDiff (J (d + 1)) R ∞ C.time :=
  contMDiff_subtype_val.comp (contMDiff_snd.comp C.identify.symm.contMDiff)

theorem isOpen_openTail (r : ℝ) : IsOpen (C.openTail r) :=
  C.region.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_Ioi.preimage C.contMDiff_time.continuous)

theorem openTail_subset_region (r : ℝ) : C.openTail r ⊆ C.region := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

theorem openTail_subset_closedTail (r : ℝ) : C.openTail r ⊆ C.closedTail r := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, (show r < C.time x from hx).le, rfl⟩

theorem closedTail_subset_openTail {a b : ℝ} (h : a < b) : C.closedTail b ⊆ C.openTail a := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h.trans_le hx, rfl⟩

private def cutoffTime (t : ℝ) : ℝ := t * Real.smoothTransition (t - 1)

private theorem contDiff_cutoffTime : ContDiff ℝ ∞ cutoffTime :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The end coordinate after cutoff, extended by zero outside the
cylinder. -/
def height (x : M) : ℝ := by
  classical
  exact if hx : x ∈ C.region then cutoffTime (C.time ⟨x, hx⟩) else 0

theorem height_zero_of_notMem_closedTail (x : M) (hx : x ∉ C.closedTail 1) : C.height x = 0 := by
  classical
  by_cases h : x ∈ C.region
  · have ht : C.time ⟨x, h⟩ < 1 := lt_of_not_ge (fun ht => hx ⟨⟨x, h⟩, ht, rfl⟩)
    rw [height, dite_eq_left h, cutoffTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · rw [height, dite_eq_right h]

/-- The cutoff glues smoothly to zero across the neck. -/
theorem contMDiff_height : ContMDiff (J (d + 1)) R ∞ C.height := by
  classical
  intro x
  by_cases hx : x ∈ C.region
  · have h₀ := (contDiff_cutoffTime.contMDiff.comp C.contMDiff_time).contMDiffAt (x := (⟨x, hx⟩ : C.region))
    have h₁ : ContMDiff (J (d + 1)) R ∞ (fun y : C.region => C.height y) := by
      convert contDiff_cutoffTime.contMDiff.comp C.contMDiff_time using 1
      ext y
      exact dite_eq_left y.property
    exact contMDiffAt_subtype_iff.mp (h₁.contMDiffAt (x := (⟨x, hx⟩ : C.region)))
  · have hx' : x ∉ C.closedTail 1 := by rintro ⟨y, _, rfl⟩; exact hx y.property
    exact contMDiffAt_const.congr_of_eventuallyEq
      (((C.closed_tail 1 zero_lt_one).isOpen_compl.eventually_mem hx').mono C.height_zero_of_notMem_closedTail)

theorem height_zero_of_notMem_region (x : M) (hx : x ∉ C.region) : C.height x = 0 := by
  classical
  exact dite_eq_right hx

/-- Far enough along the end the height is its cylinder coordinate. -/
theorem height_eq_time_of_two_le (x : C.region) (hx : 2 ≤ C.time x) : C.height x.val = C.time x := by
  classical
  rw [height, dite_eq_left x.property, cutoffTime, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A height which is locally a nonzero multiple of time is
regular at that point of the cylinder. -/
theorem mfderiv_ne_zero_of_eventually_scaled_time [IsManifold (J (d + 1)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (J (d + 1)) R ∞ f) (x : C.region) {a : ℝ} (ha : a ≠ 0)
    (h : (fun y : C.region => f y.val) =ᶠ[𝓝 x] (fun y => a * C.time y)) :
    mfderiv (J (d + 1)) R f x.val ≠ 0 := by
  let p := C.identify.symm x
  let γ₀ (t : positiveTime) := C.identify (p.1, t)
  let γ (t : positiveTime) := (γ₀ t).val
  have hγ₀ : ContMDiff R (J (d + 1)) ∞ γ₀ :=
    C.identify.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hγ : ContMDiff R (J (d + 1)) ∞ γ := contMDiff_subtype_val.comp hγ₀
  have hp : γ₀ p.2 = x := C.identify.apply_symm_apply x
  have hγx : γ p.2 = x.val := congrArg Subtype.val hp
  let A : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  have hC : Tendsto γ₀ (𝓝 p.2) (𝓝 x) := hp ▸ hγ₀.continuous.continuousAt
  have hEq : (f ∘ γ) =ᶠ[𝓝 p.2] A ∘ (Subtype.val : positiveTime → ℝ) := by
    filter_upwards [hC.eventually h] with t ht
    exact ht.trans (congrArg (fun s : ℝ => a * s)
      (congrArg (fun z : P × positiveTime => z.2.val) (C.identify.symm_apply_apply (p.1, t))))
  intro hZero
  have hZero' : mfderiv (J (d + 1)) R f (γ p.2) = 0 := hγx.symm ▸ hZero
  have hz := mfderiv_comp p.2 ((hf (γ p.2)).mdifferentiableAt (by simp))
    ((hγ p.2).mdifferentiableAt (by simp))
  have hComp : mfderiv R R (f ∘ γ) p.2 = 0 :=
    hz.trans (hZero' ▸ ContinuousLinearMap.zero_comp _)
  let k : ℝ →L[ℝ] ℝ := mfderiv R R (Subtype.val : positiveTime → ℝ) p.2
  have hA : ContMDiff R R ∞ A := A.contDiff.contMDiff
  have ht : ContMDiff R R ∞ (Subtype.val : positiveTime → ℝ) := contMDiff_subtype_val
  have hLin : mfderiv R R (A ∘ (Subtype.val : positiveTime → ℝ)) p.2 = A.comp k := by
    rw [mfderiv_comp p.2 (hA.contMDiffAt.mdifferentiableAt (by simp))
      (ht.contMDiffAt.mdifferentiableAt (by simp))]
    exact congrArg (fun B : ℝ →L[ℝ] ℝ => B.comp k)
      ((mfderiv_eq_fderiv (f := A) (x := p.2.val)).trans A.fderiv)
  let B := tangentSpaceCast R ((A ∘ Subtype.val) p.2) ((f ∘ γ) p.2)
  have hScale : B (A (k 1)) = B 0 := by
    have he := hEq.mfderiv_eq (I := R) (I' := R)
    rw [hComp, hLin] at he
    have hv : 0 = B (A (k 1)) := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
    exact hv.symm.trans B.map_zero.symm
  have ha₀ : A (k 1) = 0 := B.injective hScale
  have hK : Injective k :=
    (isLocalDiffeomorph_opensInclusion (I := R) positiveTime p.2).mfderivToContinuousLinearEquiv
      (by simp) |>.injective
  have hk₁ : k 1 ≠ 0 := fun hh => one_ne_zero (hK (hh.trans k.map_zero.symm))
  exact (mul_ne_zero ha hk₁) ha₀

/-- The signed interval for a tail, using either increasing or
decreasing time according to the sign. -/
def signedInterval (r s : ℝ) : Opens ℝ :=
  ⟨{t | r < s * t}, isOpen_lt continuous_const (continuous_const.mul continuous_id)⟩

/-- Regard an open cylinder tail as a product with a signed
height interval. -/
def signedTimeCoordinates (r s : ℝ) (hr : 0 < r) (hs : s * s = 1) :
    (P × signedInterval r s) ≃ₘ^∞⟮I.prod R, J (d + 1)⟯
      (⟨C.openTail r, C.isOpen_openTail r⟩ : Opens M) := by
  let U : Opens M := ⟨C.openTail r, C.isOpen_openTail r⟩
  let T := signedInterval r s
  let j : U → C.region := Opens.inclusion (C.openTail_subset_region r)
  let t (z : T) : positiveTime := ⟨s * z.val, hr.trans z.property⟩
  let F (p : P × T) : C.region := C.identify (p.1, t p.2)
  have hF (p : P × T) : C.time (F p) = s * p.2.val := by
    change (C.identify.symm (C.identify (p.1, t p.2))).2.val = _
    rw [C.identify.symm_apply_apply]
  have hFmem (p : P × T) : F p ∈ C.time ⁻¹' Ioi r := by
    change r < C.time (F p)
    rw [hF]
    exact p.2.property
  have hB (x : U) : r < C.time (j x) := by
    obtain ⟨z, hz, he⟩ := x.property
    exact (show z = j x from Subtype.ext he) ▸ hz
  have hScale (a : ℝ) : s * (s * a) = a := by rw [← mul_assoc, hs, one_mul]
  let G (x : U) : T := ⟨s * C.time (j x), by
    change r < s * (s * C.time (j x))
    rw [hScale]
    exact hB x⟩
  refine
    { toFun := fun p => ⟨(F p).val, ⟨F p, hFmem p, rfl⟩⟩
      invFun := fun x => ((C.identify.symm (j x)).1, G x)
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro p
    change ((C.identify.symm (F p)).1, G ⟨(F p).val, _⟩) = p
    apply Prod.ext
    · change (C.identify.symm (C.identify (p.1, t p.2))).1 = p.1
      rw [C.identify.symm_apply_apply]
    · apply Subtype.ext
      change s * C.time (F p) = p.2.val
      rw [hF, hScale]
  · intro x
    apply Subtype.ext
    have ht : t (G x) = (C.identify.symm (j x)).2 := Subtype.ext (hScale _)
    change (C.identify ((C.identify.symm (j x)).1, t (G x))).val = x.val
    rw [ht, Prod.mk.eta, C.identify.apply_symm_apply]
  · have ht : ContMDiff R R ∞ t :=
      (ContMDiff.subtypeVal_comp_iff positiveTime t).mp
        (contMDiff_const.mul contMDiff_subtype_val)
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    have hSmoothF : ContMDiff (I.prod R) (J (d + 1)) ∞ F :=
      C.identify.contMDiff.comp (contMDiff_fst.prodMk (ht.comp contMDiff_snd))
    exact (contMDiff_subtype_val (U := C.region)).comp hSmoothF
  · have hj : ContMDiff (J (d + 1)) (J (d + 1)) ∞ j := contMDiff_inclusion (C.openTail_subset_region r)
    have hG : ContMDiff (J (d + 1)) R ∞ G :=
      (ContMDiff.subtypeVal_comp_iff T G).mp (contMDiff_const.mul (C.contMDiff_time.comp hj))
    exact (contMDiff_fst.comp (C.identify.symm.contMDiff.comp hj)).prodMk hG

theorem signedTimeCoordinates_time (r s : ℝ) (hr : 0 < r) (hs : s * s = 1)
    (p : P × signedInterval r s) :
    C.time ⟨(C.signedTimeCoordinates r s hr hs p).val,
      C.openTail_subset_region r (C.signedTimeCoordinates r s hr hs p).property⟩ = s * p.2.val := by
  change (C.identify.symm (C.identify (p.1, ⟨s * p.2.val, hr.trans p.2.property⟩))).2.val = _
  rw [C.identify.symm_apply_apply]

end ProperCylindricalEnd

end

end Uniruledness.AbelianCover

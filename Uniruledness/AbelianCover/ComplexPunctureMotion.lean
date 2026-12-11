import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Moving a finite collection of complex punctures by a small homeomorphism
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology
open scoped BigOperators NNReal

noncomputable section

private def punctureBump (R : ℝ≥0) (c z : ℂ) : ℝ := max 0 (1 - dist z c / R)

private theorem punctureBump_lipschitz (R : ℝ≥0) (hR : 0 < R) (c : ℂ) :
    LipschitzWith (R⁻¹) (punctureBump R c) := by
  have hR' : 0 < (R : ℝ) := hR
  apply LipschitzWith.const_max
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_inv]
  have hc := (LipschitzWith.dist_left c).dist_le_mul y x
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] at hc
  calc
    |1 - dist x c / R - (1 - dist y c / R)| = |(dist y c - dist x c) / R| := by congr 1 <;> ring
    _ = |dist y c - dist x c| / R := by rw [abs_div, abs_of_pos hR']
    _ ≤ dist x y / R := div_le_div_of_nonneg_right hc hR'.le
    _ = (R : ℝ)⁻¹ * dist x y := by rw [div_eq_mul_inv, mul_comm]

private theorem punctureBump_center (R : ℝ≥0) (c : ℂ) : punctureBump R c c = 1 := by
  simp [punctureBump]

private theorem punctureBump_eq_zero {R : ℝ≥0} (hR : 0 < R) {c z : ℂ} (h : (R : ℝ) ≤ dist z c) :
    punctureBump R c z = 0 := by
  unfold punctureBump
  apply max_eq_left
  apply sub_nonpos.mpr
  exact (le_div_iff₀ (show 0 < (R : ℝ) from hR)).mpr (by simpa using h)

variable {ι : Type*} [Fintype ι]

/-- A weighted displacement whose summands are supported near the
original punctures. -/
def complexPunctureDisplacement (R : ℝ≥0) (c w : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, punctureBump R (c i) z • (w i - c i)

def complexPunctureMotionBound (R : ℝ≥0) (c w : ι → ℂ) : ℝ≥0 :=
  ∑ i, R⁻¹ * ‖w i - c i‖₊

set_option maxHeartbeats 13000000 in
private theorem complexPunctureDisplacement_lipschitz (R : ℝ≥0) (hR : 0 < R) (c w : ι → ℂ) :
    LipschitzWith (complexPunctureMotionBound R c w) (complexPunctureDisplacement R c w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, complexPunctureDisplacement, complexPunctureDisplacement,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖punctureBump R (c i) x • (w i - c i) - punctureBump R (c i) y • (w i - c i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ((R : ℝ)⁻¹ * ‖w i - c i‖) * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have h := (punctureBump_lipschitz R hR (c i)).dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_inv, dist_eq_norm] at h
      calc
        _ ≤ ((R : ℝ)⁻¹ * ‖x - y‖) * ‖w i - c i‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by simp [complexPunctureMotionBound, Finset.sum_mul]

private def complexPunctureMotion (R : ℝ≥0) (c w : ι → ℂ) (z : ℂ) : ℂ :=
  z + complexPunctureDisplacement R c w z

set_option backward.isDefEq.respectTransparency false in
/-- A displacement with Lipschitz constant below one gives a global
homeomorphism of the complex plane. -/
def complexPunctureMotionHomeomorph (R : ℝ≥0) (hR : 0 < R) (c w : ι → ℂ)
    (hSmall : complexPunctureMotionBound R c w < 1) : ℂ ≃ₜ ℂ := by
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.refl ℝ ℂ
  have hApprox : ApproximatesLinearOn (complexPunctureMotion R c w)
      (e : ℂ →L[ℝ] ℂ) univ (complexPunctureMotionBound R c w) := by
    intro x _ y _
    change ‖(x + complexPunctureDisplacement R c w x) - (y + complexPunctureDisplacement R c w y) -
      (x - y)‖ ≤ _
    rw [show (x + complexPunctureDisplacement R c w x) - (y + complexPunctureDisplacement R c w y) -
      (x - y) = complexPunctureDisplacement R c w x - complexPunctureDisplacement R c w y by abel]
    simpa only [dist_eq_norm] using (complexPunctureDisplacement_lipschitz R hR c w).dist_le_mul x y
  exact ApproximatesLinearOn.toHomeomorph (f := complexPunctureMotion R c w) (f' := e) hApprox
    (Or.inr (by simpa [e] using hSmall))

set_option backward.isDefEq.respectTransparency false in
/-- For separated original punctures, the homeomorphism sends each
puncture to its prescribed nearby position. -/
theorem complexPunctureMotionHomeomorph_center (R : ℝ≥0) (hR : 0 < R) (c w : ι → ℂ)
    (hSmall : complexPunctureMotionBound R c w < 1)
    (hSep : ∀ i j, i ≠ j → (R : ℝ) ≤ dist (c i) (c j)) (j : ι) :
    complexPunctureMotionHomeomorph R hR c w hSmall (c j) = w j := by
  classical
  change c j + (∑ i, punctureBump R (c i) (c j) • (w i - c i)) = w j
  rw [Finset.sum_eq_single j]
  · rw [punctureBump_center, one_smul]
    abel
  · intro i _ hi
    rw [punctureBump_eq_zero hR (hSep j i (Ne.symm hi)), zero_smul]
  · simp

/-- Nearby configurations with a uniform bound for the inverse motion. -/
abbrev complexPunctureMotionParameters (R : ℝ≥0) (c : ι → ℂ) :=
  {w : ι → ℂ // complexPunctureMotionBound R c w < 1 / 2}

private def punctureMotionFamily (R : ℝ≥0) (hR : 0 < R) (c : ι → ℂ)
    (w : complexPunctureMotionParameters R c) : ℂ ≃ₜ ℂ :=
  complexPunctureMotionHomeomorph R hR c w.val (w.property.trans (by norm_num))

set_option backward.isDefEq.respectTransparency false in
private theorem punctureMotionFamily_continuous (R : ℝ≥0) (hR : 0 < R) (c : ι → ℂ) :
    Continuous (fun p : complexPunctureMotionParameters R c × ℂ => punctureMotionFamily R hR c p.1 p.2) := by
  change Continuous (fun p : complexPunctureMotionParameters R c × ℂ =>
    p.2 + ∑ i, punctureBump R (c i) p.2 • (p.1.val i - c i))
  apply continuous_snd.add
  apply continuous_finsetSum
  intro i _
  exact ((punctureBump_lipschitz R hR (c i)).continuous.comp continuous_snd).smul
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const)

set_option backward.isDefEq.respectTransparency false in
private theorem punctureMotionFamily_dist_le (R : ℝ≥0) (hR : 0 < R) (c : ι → ℂ)
    (w : complexPunctureMotionParameters R c) (u v : ℂ) :
    dist u v ≤ 2 * dist (punctureMotionFamily R hR c w u) (punctureMotionFamily R hR c w v) := by
  let d := complexPunctureDisplacement R c w.val
  have hLip : ‖d u - d v‖ ≤ (complexPunctureMotionBound R c w.val : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using (complexPunctureDisplacement_lipschitz R hR c w.val).dist_le_mul u v
  have hBound : (complexPunctureMotionBound R c w.val : ℝ) ≤ 1 / 2 := by
    exact_mod_cast w.property.le
  have hErr := mul_le_mul_of_nonneg_right hBound (norm_nonneg (u - v))
  have hTriangle := norm_sub_le ((u + d u) - (v + d v)) (d u - d v)
  have hEq : (u + d u - (v + d v)) - (d u - d v) = u - v := by abel
  rw [hEq] at hTriangle
  rw [dist_eq_norm, dist_eq_norm]
  change ‖u - v‖ ≤ 2 * ‖(u + d u) - (v + d v)‖
  linarith

set_option maxRecDepth 3072 in
set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem continuous_inverse_family_of_uniform_dist {P : Type*} [TopologicalSpace P]
    (E : P → ℂ ≃ₜ ℂ) (hForward : Continuous (fun q : P × ℂ => E q.1 q.2))
    (hUniform : ∀ (u : P) (x y : ℂ), dist x y ≤ 2 * dist (E u x) (E u y)) :
    Continuous (fun p : P × ℂ => (E p.1).symm p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let v : ℂ := (E p.1).symm p.2
  let error (q : P × ℂ) : ℝ := dist q.2 (E q.1 v)
  have hEval : Continuous (fun q : P × ℂ => (q.1, v)) := continuous_fst.prodMk continuous_const
  have hError : Continuous error := continuous_snd.dist (hForward.comp hEval)
  have hAt : error p = 0 := by
    change dist p.2 (E p.1 ((E p.1).symm p.2)) = 0
    rw [(E p.1).apply_symm_apply, dist_self]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hOpen : IsOpen {q | error q < ε / 2} := isOpen_lt hError continuous_const
  have hIn : p ∈ {q | error q < ε / 2} := by change error p < ε / 2; rw [hAt]; exact half_pos hε
  filter_upwards [hOpen.eventually_mem hIn] with q hq
  have hDist : dist ((E q.1).symm q.2) v ≤ 2 * dist (E q.1 ((E q.1).symm q.2)) (E q.1 v) :=
    hUniform q.1 ((E q.1).symm q.2) v
  rw [(E q.1).apply_symm_apply] at hDist
  change dist ((E q.1).symm q.2) v < ε
  change error q < ε / 2 at hq
  change dist ((E q.1).symm q.2) v ≤ 2 * error q at hDist
  linarith

/-- The motion and its inverse are continuous jointly in the puncture
coordinates and in the point being moved. -/
def complexPunctureMotionFamilyHomeomorph (R : ℝ≥0) (hR : 0 < R) (c : ι → ℂ) :
    (complexPunctureMotionParameters R c × ℂ) ≃ₜ (complexPunctureMotionParameters R c × ℂ) where
  toFun p := (p.1, punctureMotionFamily R hR c p.1 p.2)
  invFun p := (p.1, (punctureMotionFamily R hR c p.1).symm p.2)
  left_inv p := Prod.ext rfl ((punctureMotionFamily R hR c p.1).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((punctureMotionFamily R hR c p.1).apply_symm_apply p.2)
  continuous_toFun := continuous_fst.prodMk (punctureMotionFamily_continuous R hR c)
  continuous_invFun := continuous_fst.prodMk (continuous_inverse_family_of_uniform_dist
    (punctureMotionFamily R hR c) (punctureMotionFamily_continuous R hR c)
    (punctureMotionFamily_dist_le R hR c))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a neighborhood of a separated configuration, the complement
of the moving punctures is a product with the original punctured plane. -/
def complexPunctureLocalTrivialization (R : ℝ≥0) (hR : 0 < R) (c : ι → ℂ)
    (hSep : ∀ i j, i ≠ j → (R : ℝ) ≤ dist (c i) (c j)) :
    (complexPunctureMotionParameters R c × ↥(range c)ᶜ) ≃ₜ
      {p : complexPunctureMotionParameters R c × ℂ // ∀ i, p.2 ≠ p.1.val i} := by
  let P := complexPunctureMotionParameters R c
  let e := complexPunctureMotionFamilyHomeomorph R hR c
  let S : Set (P × ℂ) := {p | p.2 ∉ range c}
  let T : Set (P × ℂ) := {p | ∀ i, p.2 ≠ p.1.val i}
  have hCenter (w : P) (i : ι) : punctureMotionFamily R hR c w (c i) = w.val i :=
    complexPunctureMotionHomeomorph_center R hR c w.val _ hSep i
  have hMem (p : P × ℂ) : e p ∈ T ↔ p ∈ S := by
    change (∀ i, punctureMotionFamily R hR c p.1 p.2 ≠ p.1.val i) ↔ p.2 ∉ range c
    constructor
    · rintro h ⟨i, hi⟩
      exact h i ((congrArg (punctureMotionFamily R hR c p.1) hi.symm).trans (hCenter p.1 i))
    · intro h i hi
      exact h ⟨i, (punctureMotionFamily R hR c p.1).injective ((hCenter p.1 i).trans hi.symm)⟩
  have hInv (p : T) : e.symm p.val ∈ S := by
    apply (hMem _).mp
    rw [e.apply_symm_apply]
    exact p.property
  let s : P × ↥(range c)ᶜ → P × ℂ := fun p => (p.1, p.2.val)
  have hs : Continuous s := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine
    { toFun := fun p => ⟨e (s p), (hMem (s p)).mpr p.2.property⟩
      invFun := fun p => ((e.symm p.val).1, ⟨(e.symm p.val).2, hInv p⟩)
      left_inv := ?_, right_inv := ?_
      continuous_toFun := (e.continuous.comp hs).subtype_mk _
      continuous_invFun := ?_ }
  · intro p
    have h := e.symm_apply_apply (s p)
    exact Prod.ext (congrArg (fun q : P × ℂ => q.1) h)
      (Subtype.ext (congrArg (fun q : P × ℂ => q.2) h))
  · intro p
    exact Subtype.ext (e.apply_symm_apply p.val)
  · have hCont := e.symm.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : T → P × ℂ))
    exact (continuous_fst.comp hCont).prodMk ((continuous_snd.comp hCont).subtype_mk _)

private theorem complexPunctureMotionBound_continuous_coe (R : ℝ≥0) (c : ι → ℂ) :
    Continuous (fun w : ι → ℂ => (complexPunctureMotionBound R c w : ℝ)) := by
  simp only [complexPunctureMotionBound, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_inv, coe_nnNorm]
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun w : ι → ℂ => ‖w i - c i‖) := ((continuous_apply i).sub continuous_const).norm
  exact continuous_const.mul h

private theorem exists_puncture_separation_radius (c : ι → ℂ) (hc : Function.Injective c) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ i j, i ≠ j → (R : ℝ) ≤ dist (c i) (c j) := by
  have hNear : ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → R ≤ dist (c i) (c j) := by
    simp only [eventually_all]
    intro i j hij
    have hDist : 0 < dist (c i) (c j) := dist_pos.mpr (fun h => hij (hc h))
    have hSmall : ∀ᶠ r : ℝ in 𝓝 0, r < dist (c i) (c j) :=
      isOpen_Iio.eventually_mem (show (0 : ℝ) ∈ Iio (dist (c i) (c j)) from hDist)
    exact (eventually_nhdsWithin_of_eventually_nhds hSmall).mono (fun _ h => h.le)
  have hPos : ∀ᶠ R : ℝ in 𝓝[>] (0 : ℝ), 0 < R := self_mem_nhdsWithin
  obtain ⟨r, hr, hSep⟩ := (hPos.and hNear).exists
  exact ⟨⟨r, hr.le⟩, hr, hSep⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A continuous family of finitely many distinct punctures admits
local product coordinates preserving the base point of the family. -/
theorem movingPunctureComplement_has_local_product {B : Type*} [TopologicalSpace B]
    (z : B → ι → ℂ) (hZ : Continuous z) (b : B) (hDistinct : Function.Injective (z b)) :
    ∃ (U : Set B), IsOpen U ∧ b ∈ U ∧
      ∃ e : (U × ↥(range (z b))ᶜ) ≃ₜ {p : U × ℂ // ∀ i, p.2 ≠ z p.1.val i},
        ∀ p, (e p).val.1 = p.1 := by
  let c := z b
  obtain ⟨R, hR, hSep⟩ := exists_puncture_separation_radius c hDistinct
  let P := complexPunctureMotionParameters R c
  let U : Set B := {x | complexPunctureMotionBound R c (z x) < 1 / 2}
  have hU : IsOpen U := by
    have hE : U = {x | (complexPunctureMotionBound R c (z x) : ℝ) < 1 / 2} := by
      ext x
      change complexPunctureMotionBound R c (z x) < (1 / 2 : ℝ≥0) ↔
        (complexPunctureMotionBound R c (z x) : ℝ) < (1 / 2 : ℝ)
      norm_cast
    rw [hE]
    exact isOpen_lt ((complexPunctureMotionBound_continuous_coe R c).comp hZ) continuous_const
  have hB : b ∈ U := by simp [U, complexPunctureMotionBound, c]
  let w : U → P := fun x => ⟨z x.val, x.property⟩
  have hw : Continuous w := (hZ.comp continuous_subtype_val).subtype_mk _
  let f := complexPunctureLocalTrivialization R hR c hSep
  let A := ↥(range c)ᶜ
  let T : Set (U × ℂ) := {p | ∀ i, p.2 ≠ z p.1.val i}
  let S : Set (P × ℂ) := {p | ∀ i, p.2 ≠ p.1.val i}
  let lift (p : U × A) : P × A := (w p.1, p.2)
  let liftInv (p : T) : S := ⟨(w p.val.1, p.val.2), p.property⟩
  have hLift : Continuous lift := (hw.comp continuous_fst).prodMk continuous_snd
  have hLiftInv : Continuous liftInv :=
    (((hw.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val).subtype_mk _
  have hFirstForward (p : P × A) : (f p).val.1 = p.1 := rfl
  have hFirstInverse (p : S) : (f.symm p).1 = p.val.1 := rfl
  refine ⟨U, hU, hB, ?_, ?_⟩
  · exact
      { toFun := fun p => ⟨(p.1, (f (lift p)).val.2), (f (lift p)).property⟩
        invFun := fun p => (p.val.1, (f.symm (liftInv p)).2)
        left_inv := fun p => Prod.ext rfl (by
          let q : T := ⟨(p.1, (f (lift p)).val.2), (f (lift p)).property⟩
          have h : liftInv q = f (lift p) := by
            apply Subtype.ext
            exact Prod.ext (hFirstForward (lift p)).symm rfl
          change (f.symm (liftInv q)).2 = p.2
          rw [h, f.symm_apply_apply])
        right_inv := fun p => Subtype.ext (Prod.ext rfl (by
          have h : lift (p.val.1, (f.symm (liftInv p)).2) = f.symm (liftInv p) :=
            Prod.ext (hFirstInverse (liftInv p)).symm rfl
          change (f (lift (p.val.1, (f.symm (liftInv p)).2))).val.2 = p.val.2
          rw [h, f.apply_symm_apply]))
        continuous_toFun := (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp (f.continuous.comp hLift)))).subtype_mk _
        continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp (f.symm.continuous.comp hLiftInv)) }
  · intro p
    rfl

end

end Uniruledness.AbelianCover

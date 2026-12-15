import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homeomorph.Defs

/-! The two regular levels of the local quadratic Morse model for surgery. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic Morse function in its negative and positive eigenspaces. -/
def quadraticMorseFunction (w : E × V) : ℝ := ‖w.2‖ ^ 2 - ‖w.1‖ ^ 2

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
theorem quadraticMorseFunction_swap (w : E × V) :
    quadraticMorseFunction w.swap = -quadraticMorseFunction w := by
  simp only [quadraticMorseFunction, Prod.swap]
  ring

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
private theorem negativeMorseLevel_first_ne_zero {t : ℝ} (ht : 0 < t)
    (w : {w : E × V // quadraticMorseFunction w = -t}) : w.1.1 ≠ 0 := by
  intro h
  have hs := w.2
  simp only [quadraticMorseFunction, h, norm_zero, zero_pow two_ne_zero, sub_zero] at hs
  nlinarith [sq_nonneg ‖w.1.2‖]

private theorem norm_normalization {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have h := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

set_option maxHeartbeats 1500000 in
/-- Below a Morse critical level, the negative directions have a
spherical coordinate and the positive directions have a disk coordinate. -/
def negativeQuadraticMorseLevel (t : ℝ) (ht : 0 < t) :
    (sphere (0 : E) 1 × V) ≃ₜ {w : E × V // quadraticMorseFunction w = -t} where
  toFun w := ⟨(Real.sqrt (t + ‖w.2‖ ^ 2) • (w.1 : E), w.2), by
    have h : 0 ≤ t + ‖w.2‖ ^ 2 := by positivity
    have hw : ‖(w.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp w.1.property
    simp only [quadraticMorseFunction, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hw, mul_one, Real.sq_sqrt h]
    ring⟩
  invFun w := (⟨‖w.1.1‖⁻¹ • w.1.1, mem_sphere_zero_iff_norm.mpr
    (norm_normalization (negativeMorseLevel_first_ne_zero ht w))⟩, w.1.2)
  left_inv w := by
    let r := Real.sqrt (t + ‖w.2‖ ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hw : ‖(w.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp w.1.property
    have hN : ‖r • (w.1 : E)‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖r • (w.1 : E)‖⁻¹ • (r • (w.1 : E)) = (w.1 : E)
      rw [hN, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · rfl
  right_inv w := by
    have hw := w.2
    have hR : Real.sqrt (t + ‖w.1.2‖ ^ 2) = ‖w.1.1‖ := by
      rw [show t + ‖w.1.2‖ ^ 2 = ‖w.1.1‖ ^ 2 by unfold quadraticMorseFunction at hw; linarith,
        Real.sqrt_sq (norm_nonneg _)]
    apply Subtype.ext
    apply Prod.ext
    · change Real.sqrt (t + ‖w.1.2‖ ^ 2) • (‖w.1.1‖⁻¹ • w.1.1) = w.1.1
      rw [hR, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (negativeMorseLevel_first_ne_zero ht w)), one_smul]
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.norm.pow 2))).smul
      (continuous_subtype_val.comp continuous_fst) |>.prodMk continuous_snd
  continuous_invFun := by
    have hVec : Continuous fun w : {w : E × V // quadraticMorseFunction w = -t} => w.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hNorm : Continuous fun w : {w : E × V // quadraticMorseFunction w = -t} => ‖w.1.1‖⁻¹ :=
      hVec.norm.inv₀ fun w => norm_ne_zero_iff.mpr (negativeMorseLevel_first_ne_zero ht w)
    have hSphere : Continuous (fun w : {w : E × V // quadraticMorseFunction w = -t} =>
        (⟨‖w.1.1‖⁻¹ • w.1.1, mem_sphere_zero_iff_norm.mpr
          (norm_normalization (negativeMorseLevel_first_ne_zero ht w))⟩ : sphere (0 : E) 1)) :=
      (hNorm.smul hVec).subtype_mk _
    exact hSphere.prodMk (continuous_snd.comp continuous_subtype_val)

/-- Above the critical level the positive directions have the
spherical coordinate, and the negative directions have the disk coordinate. -/
def positiveQuadraticMorseLevel (t : ℝ) (ht : 0 < t) :
    (E × sphere (0 : V) 1) ≃ₜ {w : E × V // quadraticMorseFunction w = t} :=
  (Homeomorph.prodComm _ _).trans <|
    (negativeQuadraticMorseLevel (E := V) (V := E) t ht).trans <|
      (Homeomorph.prodComm V E).subtype (fun w => by
        change quadraticMorseFunction w = -t ↔ quadraticMorseFunction w.swap = t
        rw [quadraticMorseFunction_swap, neg_eq_iff_eq_neg])

/-- The total squared radius in the lower level is the critical-value
offset plus twice the squared radius in its disk factor. -/
theorem negativeQuadraticMorseLevel_radius (t : ℝ) (ht : 0 < t)
    (z : sphere (0 : E) 1 × V) :
    let w := (negativeQuadraticMorseLevel t ht z).1
    ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = t + 2 * ‖z.2‖ ^ 2 := by
  change ‖Real.sqrt (t + ‖z.2‖ ^ 2) • (z.1 : E)‖ ^ 2 + ‖z.2‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mem_sphere_zero_iff_norm.mp z.1.property, mul_one, Real.sq_sqrt (by positivity)]
  ring

/-- The corresponding upper level has the same radius formula with the
disk factor in the negative eigenspace. -/
theorem positiveQuadraticMorseLevel_radius (t : ℝ) (ht : 0 < t)
    (z : E × sphere (0 : V) 1) :
    let w := (positiveQuadraticMorseLevel t ht z).1
    ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = t + 2 * ‖z.1‖ ^ 2 := by
  exact (add_comm _ _).trans (negativeQuadraticMorseLevel_radius t ht z.swap)

/-- A closed radial truncation below the critical level is the product
of the descending sphere with a closed disk in the ascending directions. -/
def negativeQuadraticMorseClosedPiece (t : ℝ) (ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    {z : sphere (0 : E) 1 × V // z.2 ∈ closedBall (0 : V) r} ≃ₜ
      {w : {w : E × V // quadraticMorseFunction w = -t} //
        ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 ≤ t + 2 * r ^ 2} :=
  (negativeQuadraticMorseLevel t ht).subtype fun z => by
    rw [negativeQuadraticMorseLevel_radius, mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hr]
    constructor <;> intro h <;> linarith

/-- The corresponding upper radial truncation exchanges the disk and
sphere factors. -/
def positiveQuadraticMorseClosedPiece (t : ℝ) (ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    {z : E × sphere (0 : V) 1 // z.1 ∈ closedBall (0 : E) r} ≃ₜ
      {w : {w : E × V // quadraticMorseFunction w = t} //
        ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 ≤ t + 2 * r ^ 2} :=
  (positiveQuadraticMorseLevel t ht).subtype fun z => by
    rw [positiveQuadraticMorseLevel_radius, mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hr]
    constructor <;> intro h <;> linarith

private def negativeMorseOutsideToUpper (r : ℝ) (hr : 0 ≤ r) :
    {z : sphere (0 : E) 1 × V // r < ‖z.2‖} → {z : E × sphere (0 : V) 1 // r < ‖z.1‖} := fun z =>
  have hZ : 0 < ‖z.1.2‖ := hr.trans_lt z.2
  ⟨(‖z.1.2‖ • (z.1.1 : E), ⟨‖z.1.2‖⁻¹ • z.1.2,
      mem_sphere_zero_iff_norm.mpr (norm_normalization (norm_pos_iff.mp hZ))⟩), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hZ, mem_sphere_zero_iff_norm.mp z.1.1.property, mul_one]
    exact z.2⟩

private theorem negativeMorseOutsideToUpper_continuous (r : ℝ) (hr : 0 ≤ r) :
    Continuous (negativeMorseOutsideToUpper (E := E) (V := V) r hr) := by
  let P := {z : sphere (0 : E) 1 × V // r < ‖z.2‖}
  have hV : Continuous fun z : P => z.1.2 := continuous_snd.comp continuous_subtype_val
  have hE : Continuous fun z : P => (z.1.1 : E) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hS : Continuous (fun z : P =>
      (⟨‖z.1.2‖⁻¹ • z.1.2, mem_sphere_zero_iff_norm.mpr
        (norm_normalization (norm_pos_iff.mp (hr.trans_lt z.2)))⟩ : sphere (0 : V) 1)) :=
    ((hV.norm.inv₀ fun z => (hr.trans_lt z.2).ne').smul hV).subtype_mk _
  exact ((hV.norm.smul hE).prodMk hS).subtype_mk _

/-- On the two punctured level pieces, the angular directions and
the remaining radial coordinate identify the lower and upper levels.
This identification is the shell map used by framed surgery. -/
def quadraticMorseOutsideExchange (r : ℝ) (hr : 0 ≤ r) :
    {z : sphere (0 : E) 1 × V // r < ‖z.2‖} ≃ₜ
      {z : E × sphere (0 : V) 1 // r < ‖z.1‖} where
  toFun := negativeMorseOutsideToUpper r hr
  invFun := fun z =>
    have hZ : 0 < ‖z.1.1‖ := hr.trans_lt z.2
    ⟨(⟨‖z.1.1‖⁻¹ • z.1.1, mem_sphere_zero_iff_norm.mpr
        (norm_normalization (norm_pos_iff.mp hZ))⟩, ‖z.1.1‖ • (z.1.2 : V)), by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hZ, mem_sphere_zero_iff_norm.mp z.1.2.property, mul_one]
      exact z.2⟩
  left_inv z := by
    have hZ : 0 < ‖z.1.2‖ := hr.trans_lt z.2
    have hN : ‖‖z.1.2‖ • (z.1.1 : E)‖ = ‖z.1.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hZ, mem_sphere_zero_iff_norm.mp z.1.1.property, mul_one]
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change ‖‖z.1.2‖ • (z.1.1 : E)‖⁻¹ • (‖z.1.2‖ • (z.1.1 : E)) = _
      rw [hN, smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]
    · change ‖‖z.1.2‖ • (z.1.1 : E)‖ • (‖z.1.2‖⁻¹ • z.1.2) = _
      rw [hN, smul_smul, mul_inv_cancel₀ hZ.ne', one_smul]
  right_inv z := by
    have hZ : 0 < ‖z.1.1‖ := hr.trans_lt z.2
    have hN : ‖‖z.1.1‖ • (z.1.2 : V)‖ = ‖z.1.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hZ, mem_sphere_zero_iff_norm.mp z.1.2.property, mul_one]
    apply Subtype.ext
    apply Prod.ext
    · change ‖‖z.1.1‖ • (z.1.2 : V)‖ • (‖z.1.1‖⁻¹ • z.1.1) = _
      rw [hN, smul_smul, mul_inv_cancel₀ hZ.ne', one_smul]
    · apply Subtype.ext
      change ‖‖z.1.1‖ • (z.1.2 : V)‖⁻¹ • (‖z.1.1‖ • (z.1.2 : V)) = _
      rw [hN, smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]
  continuous_toFun := negativeMorseOutsideToUpper_continuous r hr
  continuous_invFun := by
    let P := {z : E × sphere (0 : V) 1 // r < ‖z.1‖}
    have hE : Continuous fun z : P => z.1.1 := continuous_fst.comp continuous_subtype_val
    have hV : Continuous fun z : P => (z.1.2 : V) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hS : Continuous (fun z : P =>
        (⟨‖z.1.1‖⁻¹ • z.1.1, mem_sphere_zero_iff_norm.mpr
          (norm_normalization (norm_pos_iff.mp (hr.trans_lt z.2)))⟩ : sphere (0 : E) 1)) :=
      ((hE.norm.inv₀ fun z => (hr.trans_lt z.2).ne').smul hE).subtype_mk _
    exact (hS.prodMk (hE.norm.smul hV)).subtype_mk _

/-- The lower-to-upper shell map preserves the norm of the disk
coordinate. Its two angles are unchanged. -/
theorem quadraticMorseOutsideExchange_radius (r : ℝ) (hr : 0 ≤ r)
    (z : {z : sphere (0 : E) 1 × V // r < ‖z.2‖}) :
    ‖(quadraticMorseOutsideExchange r hr z).1.1‖ = ‖z.1.2‖ := by
  change ‖‖z.1.2‖ • (z.1.1 : E)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp z.1.1.property, mul_one]

section Smooth

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private theorem morseRadius_contDiff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (fun v : F => Real.sqrt (t + ‖v‖ ^ 2)) := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun _ => (by positivity : 0 < t + ‖_‖ ^ 2).ne')

omit [FiniteDimensional ℝ V] [Fact (Module.finrank ℝ V = n + 1)] in
/-- The lower level parametrization is smooth as a map into the
ambient Morse chart, including along its sphere zero section. -/
theorem negativeQuadraticMorseLevel_contMDiff (t : ℝ) (ht : 0 < t) :
    ContMDiff ((𝓡 m).prod (𝓘(ℝ, V))) (𝓘(ℝ, E × V)) ∞
      (fun z : sphere (0 : E) 1 × V => (negativeQuadraticMorseLevel t ht z).1) := by
  have hr : ContMDiff ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, ℝ) ∞
      (fun z : sphere (0 : E) 1 × V => Real.sqrt (t + ‖z.2‖ ^ 2)) :=
    (morseRadius_contDiff ht).contMDiff.comp contMDiff_snd
  have hp : ContMDiff ((𝓡 m).prod (𝓘(ℝ, V))) 𝓘(ℝ, E) ∞
      (fun z : sphere (0 : E) 1 × V => (z.1 : E)) :=
    (contMDiff_coe_sphere (n := m)).comp contMDiff_fst
  exact (hr.smul hp).prodMk_space contMDiff_snd

omit [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + 1)] in
/-- The upper level parametrization is smooth as a map into the
ambient Morse chart, including along its sphere zero section. -/
theorem positiveQuadraticMorseLevel_contMDiff (t : ℝ) (ht : 0 < t) :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓡 n)) (𝓘(ℝ, E × V)) ∞
      (fun z : E × sphere (0 : V) 1 => (positiveQuadraticMorseLevel t ht z).1) := by
  have hr : ContMDiff ((𝓘(ℝ, E)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : E × sphere (0 : V) 1 => Real.sqrt (t + ‖z.1‖ ^ 2)) :=
    (morseRadius_contDiff ht).contMDiff.comp contMDiff_fst
  have hp : ContMDiff ((𝓘(ℝ, E)).prod (𝓡 n)) 𝓘(ℝ, V) ∞
      (fun z : E × sphere (0 : V) 1 => (z.2 : V)) :=
    (contMDiff_coe_sphere (n := n)).comp contMDiff_snd
  exact contMDiff_fst.prodMk_space (hr.smul hp)

end Smooth

end

end Uniruledness.AbelianCover

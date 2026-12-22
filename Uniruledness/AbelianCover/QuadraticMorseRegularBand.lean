import Uniruledness.AbelianCover.QuadraticMorseSurgery
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Product coordinates away from the two axes of a Morse handle. -/

namespace Uniruledness.AbelianCover

open Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In the region off both axes, the total squared radius is larger
than the absolute value of the Morse height. -/
def quadraticMorseRadialBand : Opens (ℝ × ℝ) :=
  ⟨{u | |u.1| < u.2}, isOpen_lt continuous_fst.abs continuous_snd⟩

/-- The open region in the quadratic Morse chart with two nonzero
angular coordinates. -/
def quadraticMorseNonzeroDirections (E V : Type*) [NormedAddCommGroup E] [NormedAddCommGroup V] :
    Opens (E × V) :=
  ⟨{w | w.1 ≠ 0 ∧ w.2 ≠ 0},
    (isOpen_compl_singleton.preimage continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd)⟩

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev BandCoordinates (E V : Type*) [NormedAddCommGroup E] [NormedAddCommGroup V] :=
  quadraticMorseRadialBand × (Sphere E × Sphere V)

private def descendingRadius (u : quadraticMorseRadialBand) := Real.sqrt ((u.1.2 - u.1.1) / 2)
private def ascendingRadius (u : quadraticMorseRadialBand) := Real.sqrt ((u.1.2 + u.1.1) / 2)

private theorem descendingRadius_pos (u : quadraticMorseRadialBand) : 0 < descendingRadius u := by
  have h : |u.1.1| < u.1.2 := u.2
  exact Real.sqrt_pos.2 (half_pos (sub_pos.mpr (abs_lt.mp h).2))

private theorem ascendingRadius_pos (u : quadraticMorseRadialBand) : 0 < ascendingRadius u := by
  have h : |u.1.1| < u.1.2 := u.2
  exact Real.sqrt_pos.2 (half_pos (by linarith [(abs_lt.mp h).1]))

private theorem descendingRadius_sq (u : quadraticMorseRadialBand) :
    descendingRadius u ^ 2 = (u.1.2 - u.1.1) / 2 :=
  Real.sq_sqrt (half_pos (sub_pos.mpr (abs_lt.mp u.2).2) |>.le)

private theorem ascendingRadius_sq (u : quadraticMorseRadialBand) :
    ascendingRadius u ^ 2 = (u.1.2 + u.1.1) / 2 :=
  Real.sq_sqrt (by
    have h : |u.1.1| < u.1.2 := u.2
    linarith [(abs_lt.mp h).1])

private theorem scaled_sphere_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Sphere F) {r : ℝ} (hr : 0 ≤ r) : ‖r • (p : F)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp p.property, mul_one]

private def normalizeNonzeroVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) (hx : x ≠ 0) : Sphere F :=
  ⟨‖x‖⁻¹ • x, by
    have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']⟩

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
private theorem nonzeroDirections_mem (w : quadraticMorseNonzeroDirections E V) : w.1.1 ≠ 0 ∧ w.1.2 ≠ 0 :=
  w.2

private def regularBandPosition (z : BandCoordinates E V) : E × V :=
  (descendingRadius z.1 • (z.2.1 : E), ascendingRadius z.1 • (z.2.2 : V))

private def regularBandRadiusHeight (w : E × V) :=
  (quadraticMorseFunction w, ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
private theorem regularBandRadiusHeight_mem (w : quadraticMorseNonzeroDirections E V) :
    regularBandRadiusHeight w.1 ∈ quadraticMorseRadialBand := by
  have hx : 0 < ‖w.1.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (nonzeroDirections_mem w).1)
  have hy : 0 < ‖w.1.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (nonzeroDirections_mem w).2)
  change |‖w.1.2‖ ^ 2 - ‖w.1.1‖ ^ 2| < ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 2300000 in
/-- On the regular annulus of the local Morse model, the height,
total squared radius, and two angles give product coordinates. -/
def quadraticMorseRegularBand : BandCoordinates E V ≃ₜ quadraticMorseNonzeroDirections E V where
  toFun z := ⟨regularBandPosition z, by
    change descendingRadius z.1 • (z.2.1 : E) ≠ 0 ∧ ascendingRadius z.1 • (z.2.2 : V) ≠ 0
    exact ⟨norm_pos_iff.mp ((scaled_sphere_norm z.2.1 (descendingRadius_pos z.1).le).symm ▸ descendingRadius_pos z.1),
      norm_pos_iff.mp ((scaled_sphere_norm z.2.2 (ascendingRadius_pos z.1).le).symm ▸ ascendingRadius_pos z.1)⟩⟩
  invFun w := (⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩,
    normalizeNonzeroVector w.1.1 (nonzeroDirections_mem w).1,
    normalizeNonzeroVector w.1.2 (nonzeroDirections_mem w).2)
  left_inv z := by
    have hd := scaled_sphere_norm z.2.1 (descendingRadius_pos z.1).le
    have ha := scaled_sphere_norm z.2.2 (ascendingRadius_pos z.1).le
    apply Prod.ext
    · apply Subtype.ext
      change regularBandRadiusHeight (regularBandPosition z) = _
      unfold regularBandRadiusHeight quadraticMorseFunction regularBandPosition
      simp only [hd, ha, descendingRadius_sq, ascendingRadius_sq]
      exact Prod.ext (by ring) (by ring)
    · apply Prod.ext
      · apply Subtype.ext
        change ‖descendingRadius z.1 • (z.2.1 : E)‖⁻¹ • (descendingRadius z.1 • (z.2.1 : E)) = _
        rw [hd, smul_smul, inv_mul_cancel₀ (descendingRadius_pos z.1).ne', one_smul]
      · apply Subtype.ext
        change ‖ascendingRadius z.1 • (z.2.2 : V)‖⁻¹ • (ascendingRadius z.1 • (z.2.2 : V)) = _
        rw [ha, smul_smul, inv_mul_cancel₀ (ascendingRadius_pos z.1).ne', one_smul]
  right_inv w := by
    have hd : descendingRadius ⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩ = ‖w.1.1‖ := by
      change Real.sqrt ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 - (‖w.1.2‖ ^ 2 - ‖w.1.1‖ ^ 2)) / 2) = _
      rw [show (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 - (‖w.1.2‖ ^ 2 - ‖w.1.1‖ ^ 2)) / 2 = ‖w.1.1‖ ^ 2 by ring,
        Real.sqrt_sq (norm_nonneg _)]
    have ha : ascendingRadius ⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩ = ‖w.1.2‖ := by
      change Real.sqrt ((‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + (‖w.1.2‖ ^ 2 - ‖w.1.1‖ ^ 2)) / 2) = _
      rw [show (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + (‖w.1.2‖ ^ 2 - ‖w.1.1‖ ^ 2)) / 2 = ‖w.1.2‖ ^ 2 by ring,
        Real.sqrt_sq (norm_nonneg _)]
    apply Subtype.ext
    apply Prod.ext
    · change descendingRadius ⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩ •
        (‖w.1.1‖⁻¹ • w.1.1) = _
      rw [hd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzeroDirections_mem w).1), one_smul]
    · change ascendingRadius ⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩ •
        (‖w.1.2‖⁻¹ • w.1.2) = _
      rw [ha, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzeroDirections_mem w).2), one_smul]
  continuous_toFun := by
    have hB : Continuous (fun z : BandCoordinates E V => z.1.1) := continuous_subtype_val.comp continuous_fst
    have hd : Continuous fun z : BandCoordinates E V => descendingRadius z.1 :=
      Real.continuous_sqrt.comp ((continuous_snd.comp hB).sub (continuous_fst.comp hB) |>.div_const 2)
    have ha : Continuous fun z : BandCoordinates E V => ascendingRadius z.1 :=
      Real.continuous_sqrt.comp ((continuous_snd.comp hB).add (continuous_fst.comp hB) |>.div_const 2)
    have hE : Continuous (fun z : BandCoordinates E V => (z.2.1 : E)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hV : Continuous (fun z : BandCoordinates E V => (z.2.2 : V)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact ((hd.smul hE).prodMk (ha.smul hV)).subtype_mk _
  continuous_invFun := by
    have hE : Continuous fun w : quadraticMorseNonzeroDirections E V => w.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hV : Continuous fun w : quadraticMorseNonzeroDirections E V => w.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have h1 := hE.norm.pow 2
    have h2 := hV.norm.pow 2
    have hB : Continuous (fun w : quadraticMorseNonzeroDirections E V =>
        (⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩ : quadraticMorseRadialBand)) :=
      ((h2.sub h1).prodMk (h1.add h2)).subtype_mk _
    have hD : Continuous (fun w : quadraticMorseNonzeroDirections E V =>
        normalizeNonzeroVector w.1.1 (nonzeroDirections_mem w).1) :=
      ((hE.norm.inv₀ fun w => norm_ne_zero_iff.mpr (nonzeroDirections_mem w).1).smul hE).subtype_mk _
    have hA : Continuous (fun w : quadraticMorseNonzeroDirections E V =>
        normalizeNonzeroVector w.1.2 (nonzeroDirections_mem w).2) :=
      ((hV.norm.inv₀ fun w => norm_ne_zero_iff.mpr (nonzeroDirections_mem w).2).smul hV).subtype_mk _
    exact hB.prodMk (hD.prodMk hA)

/-- The first real coordinate is the original Morse function. The
second is the radial quantity preserved when moving between levels. -/
theorem quadraticMorseRegularBand_height_radius (z : BandCoordinates E V) :
    let w := (quadraticMorseRegularBand z).1
    (quadraticMorseFunction w, ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) = z.1.1 :=
  congrArg (fun u : BandCoordinates E V => u.1.1) (quadraticMorseRegularBand.left_inv z)

private theorem quadraticMorseBand_at_levels {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (-t, t + 2 * r ^ 2) ∈ quadraticMorseRadialBand ∧
      (t, t + 2 * r ^ 2) ∈ quadraticMorseRadialBand := by
  change |-t| < t + 2 * r ^ 2 ∧ |t| < t + 2 * r ^ 2
  rw [abs_neg, abs_of_pos ht]
  exact ⟨by nlinarith [sq_pos_of_pos hr], by nlinarith [sq_pos_of_pos hr]⟩

/-- Holding radius and angles fixed in the regular band agrees with
the lower level's disk coordinate on its annular collar. -/
theorem quadraticMorseRegularBand_at_negativeLevel {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p : Sphere E) (q : Sphere V) :
    (quadraticMorseRegularBand (⟨(-t, t + 2 * r ^ 2), (quadraticMorseBand_at_levels ht hr).1⟩, p, q)).1 =
      (negativeQuadraticMorseLevel t ht (p, r • (q : V))).1 := by
  have hq := scaled_sphere_norm q hr.le
  have h1 : (t + 2 * r ^ 2 - -t) / 2 = t + r ^ 2 := by ring
  have h2 : (t + 2 * r ^ 2 + -t) / 2 = r ^ 2 := by ring
  change (Real.sqrt ((t + 2 * r ^ 2 - -t) / 2) • (p : E), Real.sqrt ((t + 2 * r ^ 2 + -t) / 2) • (q : V)) =
    (Real.sqrt (t + ‖r • (q : V)‖ ^ 2) • (p : E), r • (q : V))
  rw [h1, h2, Real.sqrt_sq hr.le, hq]

/-- At the upper level the same regular band coordinates put the
disk radius in the other factor, with the same two angles. -/
theorem quadraticMorseRegularBand_at_positiveLevel {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p : Sphere E) (q : Sphere V) :
    (quadraticMorseRegularBand (⟨(t, t + 2 * r ^ 2), (quadraticMorseBand_at_levels ht hr).2⟩, p, q)).1 =
      (positiveQuadraticMorseLevel t ht (r • (p : E), q)).1 := by
  have hp := scaled_sphere_norm p hr.le
  have h1 : (t + 2 * r ^ 2 - t) / 2 = r ^ 2 := by ring
  have h2 : (t + 2 * r ^ 2 + t) / 2 = t + r ^ 2 := by ring
  change (Real.sqrt ((t + 2 * r ^ 2 - t) / 2) • (p : E), Real.sqrt ((t + 2 * r ^ 2 + t) / 2) • (q : V)) =
    (r • (p : E), Real.sqrt (t + ‖r • (p : E)‖ ^ 2) • (q : V))
  rw [h1, h2, Real.sqrt_sq hr.le, hp]

section Smooth

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev BandModel (m n : ℕ) := (𝓘(ℝ, ℝ × ℝ)).prod ((𝓡 m).prod (𝓡 n))

set_option maxHeartbeats 2500000 in
/-- The height-radius product coordinates on the regular Morse
annulus are smooth in both directions. -/
def quadraticMorseRegularBandDiffeomorph :
    BandCoordinates E V ≃ₘ^∞⟮BandModel m n, 𝓘(ℝ, E × V)⟯ quadraticMorseNonzeroDirections E V where
  toEquiv := quadraticMorseRegularBand.toEquiv
  contMDiff_toFun := by
    let U := quadraticMorseNonzeroDirections E V
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    have hB : ContMDiff (BandModel m n) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : BandCoordinates E V => z.1.1) :=
      (contMDiff_subtype_val (U := quadraticMorseRadialBand)).comp contMDiff_fst
    have hd : ContMDiff (BandModel m n) 𝓘(ℝ, ℝ) ∞ (fun z : BandCoordinates E V => descendingRadius z.1) := by
      intro z
      have h : |z.1.1.1| < z.1.1.2 := z.1.2
      have hPos : 0 < (z.1.1.2 - z.1.1.1) / 2 := half_pos (sub_pos.mpr (abs_lt.mp h).2)
      have hF : ContDiff ℝ ∞ (fun u : ℝ × ℝ => (u.2 - u.1) / 2) :=
        (contDiff_snd.sub contDiff_fst).div_const _
      exact (Real.contDiffAt_sqrt hPos.ne').contMDiffAt.comp z ((hF.contMDiff.comp hB) z)
    have ha : ContMDiff (BandModel m n) 𝓘(ℝ, ℝ) ∞ (fun z : BandCoordinates E V => ascendingRadius z.1) := by
      intro z
      have h : |z.1.1.1| < z.1.1.2 := z.1.2
      have hPos : 0 < (z.1.1.2 + z.1.1.1) / 2 := half_pos (by linarith [(abs_lt.mp h).1])
      have hF : ContDiff ℝ ∞ (fun u : ℝ × ℝ => (u.2 + u.1) / 2) :=
        (contDiff_snd.add contDiff_fst).div_const _
      exact (Real.contDiffAt_sqrt hPos.ne').contMDiffAt.comp z ((hF.contMDiff.comp hB) z)
    have hE : ContMDiff (BandModel m n) 𝓘(ℝ, E) ∞ (fun z : BandCoordinates E V => (z.2.1 : E)) :=
      (contMDiff_coe_sphere (n := m)).comp (contMDiff_fst.comp contMDiff_snd)
    have hV : ContMDiff (BandModel m n) 𝓘(ℝ, V) ∞ (fun z : BandCoordinates E V => (z.2.2 : V)) :=
      (contMDiff_coe_sphere (n := n)).comp (contMDiff_snd.comp contMDiff_snd)
    exact (hd.smul hE).prodMk_space (ha.smul hV)
  contMDiff_invFun := by
    let U := quadraticMorseNonzeroDirections E V
    have hU : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) ∞ (Subtype.val : U → E × V) := contMDiff_subtype_val
    have hE : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, E) ∞ (fun w : U => w.1.1) := contDiff_fst.contMDiff.comp hU
    have hV : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, V) ∞ (fun w : U => w.1.2) := contDiff_snd.contMDiff.comp hU
    have h1 := (contDiff_norm_sq ℝ).contMDiff.comp hE
    have h2 := (contDiff_norm_sq ℝ).contMDiff.comp hV
    have hB : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun w : U => regularBandRadiusHeight w.1) := (h2.sub h1).prodMk_space (h1.add h2)
    have hB' : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun w : U => (⟨regularBandRadiusHeight w.1, regularBandRadiusHeight_mem w⟩ : quadraticMorseRadialBand)) :=
      (ContMDiff.subtypeVal_comp_iff quadraticMorseRadialBand _).mp hB
    have hDE : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, E) ∞ (fun w : U => ‖w.1.1‖⁻¹ • w.1.1) := by
      intro w
      have hw := (nonzeroDirections_mem w).1
      have hNorm := (contDiffAt_norm ℝ hw).contMDiffAt.comp w (hE w)
      exact (hNorm.inv₀ (norm_ne_zero_iff.mpr hw)).smul (hE w)
    have hDV : ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, V) ∞ (fun w : U => ‖w.1.2‖⁻¹ • w.1.2) := by
      intro w
      have hw := (nonzeroDirections_mem w).2
      have hNorm := (contDiffAt_norm ℝ hw).contMDiffAt.comp w (hV w)
      exact (hNorm.inv₀ (norm_ne_zero_iff.mpr hw)).smul (hV w)
    have hD : ContMDiff 𝓘(ℝ, E × V) (𝓡 m) ∞ (fun w : U => normalizeNonzeroVector w.1.1 (nonzeroDirections_mem w).1) :=
      hDE.codRestrict_sphere (fun w => (normalizeNonzeroVector w.1.1 (nonzeroDirections_mem w).1).2)
    have hA : ContMDiff 𝓘(ℝ, E × V) (𝓡 n) ∞ (fun w : U => normalizeNonzeroVector w.1.2 (nonzeroDirections_mem w).2) :=
      hDV.codRestrict_sphere (fun w => (normalizeNonzeroVector w.1.2 (nonzeroDirections_mem w).2).2)
    exact hB'.prodMk (hD.prodMk hA)

end Smooth

end

end Uniruledness.AbelianCover

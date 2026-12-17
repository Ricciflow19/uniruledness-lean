import Uniruledness.AbelianCover.NativeSurgeryHandleCoordinateModel

/-! The exact source, target, and polar description of the standard surgery transition. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped Topology

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M]

private abbrev Sphere (V : Type*) [NormedAddCommGroup V] := sphere (0 : V) 1

private theorem norm_smul_of_pos_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (p : Sphere E) : ‖s • (p : E)‖ = s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mem_sphere_zero_iff_norm.mp p.2, mul_one]

set_option maxHeartbeats 3600000 in
/-- A transition which exchanges the sphere factors at the radius recorded
by the cutoff has exactly the annular target. Each source point has the
matching lower and upper polar expressions. -/
theorem framedSurgeryTransition_target_and_polar
    (tube : OpenPartialHomeomorph (Sphere E × V) M) {a b R : ℝ}
    (ha : 0 < a) (hab : a < b) (hbR : b < R)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (nativeSurgeryHandleOpen (E := E) (V := V) b))
    (hES : e.source = {x | ρ x.1 < b})
    (hSwap : ∀ x ∈ e.source, let z := tube.symm x.1;
      (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) :
    e.target = {y | a < ‖y.1.1‖} ∧
      ∀ x ∈ e.source, ∃ (s : ℝ) (p : Sphere E) (q : Sphere V),
        s ∈ Ioo a b ∧ x.1 = tube (p, s • (q : V)) ∧ (e x).1 = (s • (p : E), q) := by
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let K := nativeSurgeryHandleOpen (E := E) (V := V) b
  have hPolar (x : U) (hx : x ∈ e.source) : ∃ (s : ℝ) (p : Sphere E) (q : Sphere V),
      s ∈ Ioo a b ∧ x.1 = tube (p, s • (q : V)) ∧ (e x).1 = (s • (p : E), q) := by
    have hax : a < ρ x.1 := x.2
    have hbx : ρ x.1 < b := by
      change x ∈ {x : U | ρ x.1 < b}
      rwa [← hES]
    have hxIn : x.1 ∈ tube '' (univ ×ˢ ball (0 : V) b) := hBelow ▸ (show x.1 ∈ ρ ⁻¹' Iio b from hbx)
    obtain ⟨⟨p, v⟩, ⟨_, hv⟩, hX⟩ := hxIn
    change v ∈ ball (0 : V) b at hv
    have hvb := mem_ball_zero_iff.mp hv
    have hSource : (p, v) ∈ tube.source := by
      rw [hTube]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hvb.trans hbR)⟩
    have hinv : tube.symm x.1 = (p, v) := hX ▸ tube.left_inv hSource
    have hs : ρ x.1 = ‖v‖ := hX ▸ hRadius p v hvb.le
    have hpos := ha.trans hax
    have hq : ‖(ρ x.1)⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← hs, inv_mul_cancel₀ hpos.ne']
    let q : Sphere V := ⟨(ρ x.1)⁻¹ • v, mem_sphere_zero_iff_norm.mpr hq⟩
    have hRecompose : ρ x.1 • (q : V) = v := by
      change ρ x.1 • ((ρ x.1)⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hE := hSwap x hx
    change (e x).1.1 = ρ x.1 • (tube.symm x.1).1.1 ∧
      ((e x).1.2 : V) = (ρ x.1)⁻¹ • (tube.symm x.1).2 at hE
    rw [hinv] at hE
    exact ⟨ρ x.1, p, q, ⟨hax, hbx⟩, by rw [hRecompose, hX], Prod.ext hE.1 (Subtype.ext hE.2)⟩
  refine ⟨?_, hPolar⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, p, q, hs, _, hY⟩ := hPolar (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at hY
    change a < ‖y.1.1‖
    rw [hY, norm_smul_of_pos_unit (ha.trans hs.1)]
    exact hs.1
  · intro hy
    change a < ‖y.1.1‖ at hy
    let s := ‖y.1.1‖
    have hs : 0 < s := ha.trans hy
    have hb : s < b := y.2
    let p : Sphere E := ⟨s⁻¹ • y.1.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      exact inv_mul_cancel₀ hs.ne')⟩
    let q := y.1.2
    have hsP : s • (p : E) = y.1.1 := by
      change s • (s⁻¹ • y.1.1) = y.1.1
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hv : ‖s • (q : V)‖ = s := norm_smul_of_pos_unit hs q
    have hR : ρ (tube (p, s • (q : V))) = s :=
      (hRadius p _ (hv.trans_le hb.le)).trans hv
    let x : U := ⟨tube (p, s • (q : V)), by change a < ρ (tube (p, s • (q : V))); rwa [hR]⟩
    have hx : x ∈ e.source := by
      rw [hES]
      change ρ (tube (p, s • (q : V))) < b
      rwa [hR]
    have hIn : (p, s • (q : V)) ∈ tube.source := by
      rw [hTube]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt (hb.trans hbR))⟩
    have hBack : tube.symm x.1 = (p, s • (q : V)) := tube.left_inv hIn
    have hRad : ρ x.1 = s := hR
    have hE := hSwap x hx
    change (e x).1.1 = ρ x.1 • (tube.symm x.1).1.1 ∧
      ((e x).1.2 : V) = (ρ x.1)⁻¹ • (tube.symm x.1).2 at hE
    rw [hBack, hRad] at hE
    have heq : e x = y := by
      apply Subtype.ext
      apply Prod.ext
      · exact hE.1.trans hsP
      · apply Subtype.ext
        change ((e x).1.2 : V) = (q : V)
        rw [hE.2, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    exact heq ▸ e.map_source hx

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.FramedCoreComplementFundamentalGroup
import Mathlib.Topology.Homotopy.Equiv

/-! Push the punctured tube radially away from the deleted disk. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology unitInterval
open scoped ContinuousMap

noncomputable section

universe u

variable {E V W : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace W]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- The radial cutoff is positive precisely away from the tube core. -/
theorem framedTubeCore_complement_eq_radialPositive
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {b : ℝ} (hb : 0 < b) (ρ : W → ℝ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b)) :
    (framedTubeCore tube)ᶜ = {x : W | 0 < ρ x} := by
  ext x
  constructor
  · intro hx
    change 0 < ρ x
    by_contra! h
    have hx' : x ∈ ρ ⁻¹' Iio b := h.trans_lt hb
    rw [hBelow] at hx'
    obtain ⟨⟨p, v⟩, hv, rfl⟩ := hx'
    have hNorm : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv.2
    rw [hRadius p v hNorm.le] at h
    have hZero : v = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    exact hx ⟨p, by rw [hZero]⟩
  · intro hx hc
    obtain ⟨p, rfl⟩ := hc
    change 0 < ρ (tube (p, 0)) at hx
    rw [hRadius p 0 (by simpa using hb.le), norm_zero] at hx
    exact lt_irrefl _ hx

/-- The radial motion of a punctured tube increases its radius, ends
past the prescribed cutoff, and fixes the points already past it. -/
structure FramedTubeExteriorMotion (ρ : W → ℝ) (c : ℝ) where
  motion : C(I × {w : W | 0 < ρ w}, W)
  start (x : {w : W | 0 < ρ w}) : motion (0, x) = x.val
  finish (x : {w : W | 0 < ρ w}) : c ≤ ρ (motion (1, x))
  radius_le (z : I × {w : W | 0 < ρ w}) : ρ z.2.val ≤ ρ (motion z)
  radius_le_max (z : I × {w : W | 0 < ρ w}) : ρ (motion z) ≤ max (ρ z.2.val) c
  fix (z : I × {w : W | 0 < ρ w}) : c ≤ ρ z.2.val → motion z = z.2.val

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- Increase the radius of every nonzero normal coordinate to at least
the chosen cutoff along its ray. -/
def framedTube_radialExterior_motion
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {c b r : ℝ} (hc : 0 < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b)) :
    FramedTubeExteriorMotion ρ c := by
  classical
  let D := {x : W | 0 < ρ x}
  let A := {z : I × D | ρ z.2.1 < b}
  let B := {z : I × D | c < ρ z.2.1}
  let a0 (z : I × D) := tube.symm z.2.1
  let s (z : I × D) := max (ρ z.2.1) (z.1.1 * c)
  let shift (z : I × D) := ((a0 z).1, (s z / ρ z.2.1) • (a0 z).2)
  let F (z : I × D) := if z ∈ A then tube (shift z) else z.2.1
  have hρD : Continuous (fun z : I × D => ρ z.2.1) :=
    hρ.comp (continuous_subtype_val.comp continuous_snd)
  have hA : IsOpen A := isOpen_lt hρD continuous_const
  have hB : IsOpen B := isOpen_lt continuous_const hρD
  have hTarget (z : I × D) (hz : z ∈ A) : z.2.1 ∈ tube.target := by
    have hz' : z.2.1 ∈ ρ ⁻¹' Iio b := hz
    rw [hBelow] at hz'
    obtain ⟨y, hy, hyEq⟩ := hz'
    have hys : y ∈ tube.source := hTube.symm ▸ ⟨hy.1, ball_subset_ball hbr.le hy.2⟩
    exact hyEq ▸ tube.map_source hys
  have hOld (z : I × D) (hz : z ∈ A) : ‖(a0 z).2‖ = ρ z.2.1 := by
    have hz' : z.2.1 ∈ ρ ⁻¹' Iio b := hz
    rw [hBelow] at hz'
    obtain ⟨y, hy, hyEq⟩ := hz'
    have hys : y ∈ tube.source := hTube.symm ▸ ⟨hy.1, ball_subset_ball hbr.le hy.2⟩
    have hyb : ‖y.2‖ < b := by simpa only [mem_ball, dist_zero_right] using hy.2
    change ‖(tube.symm z.2.1).2‖ = ρ z.2.1
    rw [← hyEq, tube.left_inv hys, hRadius y.1 y.2 hyb.le]
  have hSLow (z : I × D) : ρ z.2.1 ≤ s z := le_max_left _ _
  have hSHigh (z : I × D) (hz : z ∈ A) : s z < b := by
    have hc : 0 ≤ c := hc.le
    have ht : z.1.1 * c ≤ c := mul_le_of_le_one_left hc z.1.2.2
    exact max_lt hz (ht.trans_lt hcb)
  have hShift (z : I × D) (hz : z ∈ A) : ‖(shift z).2‖ = s z := by
    have hR := z.2.2
    have hs : 0 < s z := hR.trans_le (hSLow z)
    change ‖(s z / ρ z.2.1) • (a0 z).2‖ = s z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hR), hOld z hz,
      div_mul_cancel₀ _ hR.ne']
  have hShiftSource (z : I × D) (hz : z ∈ A) : shift z ∈ tube.source := by
    rw [hTube]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball, dist_zero_right, hShift z hz]
    exact (hSHigh z hz).trans hbr
  have hFA (z : I × D) (hz : z ∈ A) : F z = tube (shift z) := if_pos hz
  have hFRhoA (z : I × D) (hz : z ∈ A) : ρ (F z) = s z := by
    rw [hFA z hz, hRadius _ _ (by rw [hShift z hz]; exact (hSHigh z hz).le), hShift z hz]
  have hFix (z : I × D) (hs : s z = ρ z.2.1) : F z = z.2.1 := by
    by_cases hz : z ∈ A
    · rw [hFA z hz]
      have hShift0 : shift z = a0 z := by
        change ((a0 z).1, (s z / ρ z.2.1) • (a0 z).2) = a0 z
        have hp : 0 < ρ z.2.1 := z.2.2
        rw [hs, div_self hp.ne', one_smul]
      exact hShift0 ▸ tube.right_inv (hTarget z hz)
    · simp [F, hz]
  have hFB (z : I × D) (hz : z ∈ B) : F z = z.2.1 := by
    have ht : z.1.1 * c ≤ c := mul_le_of_le_one_left hc.le z.1.2.2
    exact hFix z (max_eq_left (ht.trans (le_of_lt hz)))
  have hLower (z : I × D) : ρ z.2.1 ≤ ρ (F z) := by
    by_cases hz : z ∈ A
    · rw [hFRhoA z hz]
      exact hSLow z
    · simp [F, hz]
  have hAtZero (x : D) : F (0, x) = x.1 := by
    apply hFix
    change max (ρ x.1) (0 * c) = ρ x.1
    rw [zero_mul, max_eq_left (le_of_lt x.2)]
  have hAtOne (x : D) : c ≤ ρ (F (1, x)) := by
    by_cases hx : (1, x) ∈ A
    · rw [hFRhoA _ hx]
      change c ≤ max (ρ x.1) (1 * c)
      rw [one_mul]
      exact le_max_right _ _
    · have hxb : b ≤ ρ x.1 := le_of_not_gt hx
      exact hcb.le.trans (hxb.trans (hLower (1, x)))
  have hFACont : ContinuousOn F A := by
    have hA0 : ContinuousOn a0 A := tube.continuousOn_invFun.comp
      (continuous_subtype_val.comp continuous_snd).continuousOn hTarget
    have hSCont : Continuous s := hρD.max ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have hShiftCont : ContinuousOn shift A :=
      hA0.fst.prodMk ((hSCont.continuousOn.div hρD.continuousOn (fun z _ => ne_of_gt z.2.2)).smul hA0.snd)
    exact (tube.continuousOn.comp hShiftCont hShiftSource).congr hFA
  have hFBCont : ContinuousOn F B :=
    ((continuous_subtype_val.comp continuous_snd).continuousOn).congr hFB
  have hCover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z ∈ A
    · exact Or.inl h
    · exact Or.inr (hcb.trans_le (le_of_not_gt h))
  have hCont : Continuous F := continuousOn_univ.mp (hCover ▸ hFACont.union_of_isOpen hFBCont hA hB)
  refine ⟨⟨F, hCont⟩, hAtZero, hAtOne, hLower, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ A
    · change ρ (F z) ≤ max (ρ z.2.1) c
      rw [hFRhoA z hz]
      exact max_le_max_left _ (mul_le_of_le_one_left hc.le z.1.2.2)
    · change ρ (F z) ≤ max (ρ z.2.1) c
      rw [show F z = z.2.1 from if_neg hz]
      exact le_max_left _ _
  · intro z hz
    have ht : z.1.1 * c ≤ c := mul_le_of_le_one_left hc.le z.1.2.2
    exact hFix z (max_eq_left (ht.trans hz))

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- The punctured tube complement and the exterior of a smaller
closed tube have the same homotopy type. The forward map is the
canonical inclusion of the exterior into the core complement. -/
def framedTube_radialExterior_homotopyEquiv
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b)) :
    let U := {x : W | a < ρ x}
    let D := {x : W | 0 < ρ x}
    U ≃ₕ D := by
  let U := {x : W | a < ρ x}
  let D := {x : W | 0 < ρ x}
  let f : C(U, D) := ⟨fun x => ⟨x.1, ha.trans x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let M := framedTube_radialExterior_motion tube (ha.trans hac) hcb hbr hTube ρ hρ hRadius hBelow
  let g : C(D, U) :=
    ⟨fun x => ⟨M.motion (1, x), hac.trans_le (M.finish x)⟩,
      (M.motion.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
  · have hom : (ContinuousMap.id U).Homotopy (g.comp f) :=
      { toFun := fun z => ⟨M.motion (z.1, f z.2), z.2.2.trans_le (M.radius_le (z.1, f z.2))⟩
        continuous_toFun := (M.motion.continuous.comp
          (continuous_fst.prodMk (f.continuous.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (M.start (f x))
        map_one_left := fun _ => rfl }
    exact ⟨hom.symm⟩
  · have hom : (ContinuousMap.id D).Homotopy (f.comp g) :=
      { toFun := fun z => ⟨M.motion z, show 0 < ρ (M.motion z) from
          (show 0 < ρ z.2.1 from z.2.2).trans_le (M.radius_le z)⟩
        continuous_toFun := M.motion.continuous.subtype_mk _
        map_zero_left := fun x => Subtype.ext (M.start x)
        map_one_left := fun _ => rfl }
    exact ⟨hom.symm⟩

end

end Uniruledness.AbelianCover

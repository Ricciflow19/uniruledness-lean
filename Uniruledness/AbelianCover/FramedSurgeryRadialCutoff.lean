import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Radius functions and compact truncations for framed surgery. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set Topology
open scoped Topology

noncomputable section

variable {P V M : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Extend the radius of a framed tube by a constant outside a smaller tube.
The level sets below the cutoff radius are the images of the corresponding
disks in the framing. -/
theorem exists_framedTube_radial_cutoff_constant_outside [CompactSpace P] [T2Space M]
    (e : OpenPartialHomeomorph (P × V) M) {r R : ℝ}
    (he : e.source = univ ×ˢ ball (0 : V) r) (hR : R < r) :
    ∃ ρ : M → ℝ, Continuous ρ ∧
      (∀ p v, ‖v‖ ≤ R → ρ (e (p, v)) = ‖v‖) ∧
      (∀ b ≤ R, ρ ⁻¹' Iio b = e '' (univ ×ˢ ball (0 : V) b)) ∧ EqOn ρ (fun _ => R) e.targetᶜ := by
  classical
  let ρ (x : M) := if x ∈ e.target then min R ‖(e.symm x).2‖ else R
  let D : Set (P × V) := univ ×ˢ closedBall (0 : V) R
  have hD : D ⊆ e.source := by
    rw [he]
    exact prod_mono Subset.rfl (closedBall_subset_ball hR)
  have hDisc : IsClosed (e '' D) :=
    ((isCompact_univ.prod (isCompact_closedBall (0 : V) R)).image_of_continuousOn
      (e.continuousOn_toFun.mono hD)).isClosed
  have hOuter (x : M) (hx : x ∉ e '' D) : ρ x = R := by
    by_cases hy : x ∈ e.target
    · have hz : R < ‖(e.symm x).2‖ := by
        by_contra! hz
        exact hx ⟨e.symm x, ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hz⟩, e.right_inv hy⟩
      exact (ite_eq_left hy).trans (min_eq_left hz.le)
    · exact ite_eq_right hy
  have hRho : Continuous ρ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ e.target
    · have hC : ContinuousAt (fun y => min R ‖(e.symm y).2‖) x :=
        continuousAt_const.min ((e.symm.continuousAt hx).snd.norm)
      exact hC.congr_of_eventuallyEq ((e.open_target.eventually_mem hx).mono fun y hy => ite_eq_left hy)
    · have hxD : x ∉ e '' D := fun ⟨y, hy, hw⟩ => hx (hw ▸ e.map_source (hD hy))
      exact continuousAt_const.congr_of_eventuallyEq
        (hDisc.isOpen_compl.eventually_mem hxD |>.mono fun y hy => hOuter y hy)
  refine ⟨ρ, hRho, ?_, ?_, fun _ hx => ite_eq_right hx⟩
  · intro p v hv
    have hz : (p, v) ∈ D := ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hv⟩
    simp only [ρ, ite_eq_left (e.map_source (hD hz)), e.left_inv (hD hz), min_eq_right hv]
  · intro b hb
    ext x
    constructor
    · intro hx
      have hx' : ρ x < b := hx
      have hy : x ∈ e.target := by
        by_contra hn
        change (if x ∈ e.target then min R ‖(e.symm x).2‖ else R) < b at hx'
        rw [ite_eq_right hn] at hx'
        exact (not_lt_of_ge hb) hx'
      have hz : ‖(e.symm x).2‖ < b := by
        change (if x ∈ e.target then min R ‖(e.symm x).2‖ else R) < b at hx'
        rw [ite_eq_left hy, min_lt_iff] at hx'
        exact hx'.resolve_left (not_lt_of_ge hb)
      exact ⟨e.symm x, ⟨mem_univ _, by simpa only [mem_ball, dist_zero_right] using hz⟩, e.right_inv hy⟩
    · rintro ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩
      have hvb : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv
      have hz : (p, v) ∈ D :=
        ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hvb.le.trans hb⟩
      change ρ (e (p, v)) < b
      simp only [ρ, ite_eq_left (e.map_source (hD hz)), e.left_inv (hD hz), min_lt_iff]
      exact Or.inr hvb

/-- A continuous radial cutoff gives the original radius below the
chosen cutoff and has exactly the corresponding framed disk sublevels. -/
theorem exists_framedTube_radial_cutoff [CompactSpace P] [T2Space M]
    (e : OpenPartialHomeomorph (P × V) M) {r R : ℝ}
    (he : e.source = univ ×ˢ ball (0 : V) r) (hR : R < r) :
    ∃ ρ : M → ℝ, Continuous ρ ∧
      (∀ p v, ‖v‖ ≤ R → ρ (e (p, v)) = ‖v‖) ∧
      (∀ b ≤ R, ρ ⁻¹' Iio b = e '' (univ ×ˢ ball (0 : V) b)) := by
  obtain ⟨ρ, hρ, hRadius, hBelow, _⟩ := exists_framedTube_radial_cutoff_constant_outside e he hR
  exact ⟨ρ, hρ, hRadius, hBelow⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The exterior of an inner radial cutoff has compact outer truncations
whenever the ambient manifold is compact. -/
theorem isCompact_radialExterior_cutoff [CompactSpace M] (ρ : M → ℝ) (hρ : Continuous ρ)
    {a c : ℝ} (hac : a < c) :
    IsCompact {x : {p : M // a < ρ p} | c ≤ ρ x.1} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hImage : Subtype.val '' {x : {p : M // a < ρ p} | c ≤ ρ x.1} = {x | c ≤ ρ x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hac.trans_le hx⟩, hx, rfl⟩
  rw [hImage]
  exact (isClosed_le continuous_const hρ).isCompact

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.FramedSurgeryCylinderCharts
import Uniruledness.AbelianCover.FramedSurgeryCommonCylinder

/-! Cover the complement of the removed disk by a cylinder and an outer open set. -/

namespace Uniruledness.AbelianCover

open Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

universe u

section Tube

variable {P V M : Type u} [TopologicalSpace P] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The closed disk in a compact framed tube has closed image. -/
theorem isClosed_framedTube_closedDisk [CompactSpace P]
    (tube : OpenPartialHomeomorph (P × V) M) {a R : ℝ} (haR : a < R)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R) :
    IsClosed (tube '' (univ ×ˢ closedBall (0 : V) a)) := by
  have hSub : univ ×ˢ closedBall (0 : V) a ⊆ tube.source := by
    rw [hTube]
    exact prod_mono Subset.rfl (closedBall_subset_ball haR)
  exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (tube.continuousOn_toFun.mono hSub)).isClosed

/-- The complement of the closed disk removed from a framed tube. -/
def framedTubeExterior [CompactSpace P] (tube : OpenPartialHomeomorph (P × V) M) {a R : ℝ}
    (haR : a < R) (hTube : tube.source = univ ×ˢ ball (0 : V) R) : Opens M :=
  ⟨(tube '' (univ ×ˢ closedBall (0 : V) a))ᶜ, (isClosed_framedTube_closedDisk tube haR hTube).isOpen_compl⟩

omit [T2Space M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A cutoff specified only inside the cap and on its strict sublevel
still determines the same exterior. -/
theorem framedTube_radialExterior_eq_compl_closedDisk
    (tube : OpenPartialHomeomorph (P × V) M) (ρ : M → ℝ) {a b : ℝ} (hab : a < b)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b)) :
    {x | a < ρ x} = (tube '' (univ ×ˢ closedBall (0 : V) a))ᶜ := by
  ext x
  change a < ρ x ↔ x ∉ tube '' (univ ×ˢ closedBall (0 : V) a)
  suffices h : ρ x ≤ a ↔ x ∈ tube '' (univ ×ˢ closedBall (0 : V) a) by
    simpa only [not_le] using not_congr h
  constructor
  · intro hx
    have hx' : x ∈ ρ ⁻¹' Iio b := hx.trans_lt hab
    rw [hBelow] at hx'
    obtain ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩ := hx'
    have hv' : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv
    rw [hRadius p v hv'.le] at hx
    exact ⟨(p, v), ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using hx⟩, rfl⟩
  · rintro ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩
    have hv' : ‖v‖ ≤ a := by simpa only [mem_closedBall, dist_zero_right] using hv
    rwa [hRadius p v (hv'.trans hab.le)]

omit [T2Space M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Inside the tube, being outside a closed disk is exactly the strict
radial inequality. The injectivity of the tube excludes accidental
intersections with another disk fiber. -/
theorem framedTube_not_mem_closedDisk_iff
    (tube : OpenPartialHomeomorph (P × V) M) {a R : ℝ} (haR : a < R)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R) (z : P × V) (hz : z ∈ tube.source) :
    tube z ∉ tube '' (univ ×ˢ closedBall (0 : V) a) ↔ a < ‖z.2‖ := by
  suffices h : tube z ∈ tube '' (univ ×ˢ closedBall (0 : V) a) ↔ ‖z.2‖ ≤ a by
    simpa only [not_le] using not_congr h
  constructor
  · rintro ⟨w, hw, hwz⟩
    have hwT : w ∈ tube.source := by
      rw [hTube]
      exact ⟨hw.1, closedBall_subset_ball haR hw.2⟩
    have hEq := tube.injOn hwT hz hwz
    simpa only [← hEq, mem_closedBall, dist_zero_right] using hw.2
  · intro h
    exact ⟨z, ⟨mem_univ _, by simpa only [mem_closedBall, dist_zero_right] using h⟩, rfl⟩

end Tube

variable {E V M A H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [ChartedSpace H M]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cylinder (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev Model (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)

set_option maxHeartbeats 2200000 in
/-- The exterior is covered by the logarithmic cylinder and the part
outside a larger closed disk. Their overlap is a strict strip in the
same cylinder coordinate used for the handle annulus. -/
theorem exists_framedSurgeryExterior_cover
    (I : ModelWithCorners ℝ A H) {m n : ℕ}
    [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    [CompactSpace (Sphere E)] (p₀ : Sphere E) (q₀ : Sphere V)
    (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) I ∞ tube tube.source)
    (hTubeInv : ContMDiffOn I ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a l b R : ℝ} (ha : 0 < a) (hal : a < l) (hlb : l < b) (hbR : b < R)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R) :
    let U := framedTubeExterior tube (hal.trans (hlb.trans hbR)) hSource
    let W : Opens U := ⟨Subtype.val ⁻¹' framedTubeExterior tube (hlb.trans hbR) hSource,
      (framedTubeExterior tube (hlb.trans hbR) hSource).isOpen.preimage continuous_subtype_val⟩
    ∃ F : OpenPartialHomeomorph (Cylinder E V) U,
      F.source = {y | y.1.1 ∈ Ioo (Real.log a) (Real.log b)} ∧
      (∀ y ∈ F.source, (F y).1 = tube (y.1.2, Real.exp y.1.1 • (y.2 : V))) ∧
      ContMDiffOn (Model m n) I ∞ F F.source ∧ ContMDiffOn I (Model m n) ∞ F.symm F.target ∧
      (∀ x : U, x ∈ F.target ∨ x ∈ W) ∧
      ∀ y ∈ F.source, F y ∈ W ↔ Real.log l < y.1.1 := by
  let U := framedTubeExterior tube (hal.trans (hlb.trans hbR)) hSource
  let W : Opens U := ⟨Subtype.val ⁻¹' framedTubeExterior tube (hlb.trans hbR) hSource,
    (framedTubeExterior tube (hlb.trans hbR) hSource).isOpen.preimage continuous_subtype_val⟩
  obtain ⟨F₀, _, hFS, _, hFT, _, hFE, _, hFSm, hFI, _, _⟩ :=
    exists_framedSurgeryCylinder_charts I (m := m) (n := n) p₀ q₀ tube hTube hTubeInv ha
      (hal.trans hlb) hbR.le hSource
  have hTubeSource (z : Sphere E × V) (hz : ‖z.2‖ < b) : z ∈ tube.source := by
    rw [hSource]
    exact ⟨mem_univ _, by simpa only [mem_ball, dist_zero_right] using hz.trans hbR⟩
  have hSub : F₀.target ⊆ U := by
    rw [hFT]
    rintro _ ⟨z, hz, rfl⟩
    exact (framedTube_not_mem_closedDisk_iff tube (hal.trans (hlb.trans hbR)) hSource z
      (hTubeSource z hz.2.2)).mpr hz.2.1
  let y₀ : Cylinder E V := ((Real.log l, p₀), q₀)
  have hy₀ : y₀ ∈ F₀.source := hFS.symm ▸ ⟨Real.log_lt_log ha hal, Real.log_lt_log (ha.trans hal) hlb⟩
  have hUN : Nonempty U := ⟨⟨F₀ y₀, hSub (F₀.map_source hy₀)⟩⟩
  obtain ⟨F, hS, hE, hSm, hInv⟩ := exists_smoothChart_restrictTarget (Model m n) I F₀ U hUN hSub hFSm hFI
  refine ⟨F, hS.trans hFS, fun y hy => (hE y hy).trans (hFE y), hSm, hInv, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ W
    · exact Or.inr hx
    · left
      change ¬x.1 ∉ tube '' (univ ×ˢ closedBall (0 : V) l) at hx
      obtain ⟨z, hz, hZX⟩ := not_not.mp hx
      have hL : ‖z.2‖ ≤ l := by simpa only [mem_closedBall, dist_zero_right] using hz.2
      have hA : a < ‖z.2‖ := (framedTube_not_mem_closedDisk_iff tube (hal.trans (hlb.trans hbR))
        hSource z (hTubeSource z (hL.trans_lt hlb))).mp (hZX.symm ▸ x.2)
      have hxT : x.1 ∈ F₀.target := by
        rw [hFT]
        exact ⟨z, ⟨mem_univ _, hA, hL.trans_lt hlb⟩, hZX⟩
      have hy : F₀.symm x.1 ∈ F.source := hS.symm ▸ F₀.map_target hxT
      have hEq : F (F₀.symm x.1) = x := Subtype.ext ((hE _ hy).trans (F₀.right_inv hxT))
      exact hEq ▸ F.map_source hy
  · intro y hy
    let z : Sphere E × V := (y.1.2, Real.exp y.1.1 • (y.2 : V))
    have hRad : ‖z.2‖ = Real.exp y.1.1 := by
      change ‖Real.exp y.1.1 • (y.2 : V)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eq_of_mem_sphere, mul_one]
    have hy' : y.1.1 ∈ Ioo (Real.log a) (Real.log b) := by
      have h := hy
      rw [hS, hFS] at h
      exact h
    have hz : ‖z.2‖ < b := by rw [hRad, ← Real.lt_log_iff_exp_lt (ha.trans (hal.trans hlb))]; exact hy'.2
    change (F y).1 ∉ tube '' (univ ×ˢ closedBall (0 : V) l) ↔ _
    rw [(hE y hy).trans (hFE y), framedTube_not_mem_closedDisk_iff tube (hlb.trans hbR) hSource z
      (hTubeSource z hz), hRad, Real.log_lt_iff_lt_exp (ha.trans hal)]

end

end Uniruledness.AbelianCover

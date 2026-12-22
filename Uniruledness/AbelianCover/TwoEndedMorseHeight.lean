import Uniruledness.AbelianCover.ProperCylindricalEndHeight

/-! Two disjoint smooth cylinder ends with a compact intervening
part give a proper Morse height. The height is minus time on the
lower end and time on the upper end. -/

namespace Uniruledness.AbelianCover

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
  [IsManifold (J (d + 1)) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
variable {E H P E' H' P' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace P'] [ChartedSpace H' P']
variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}

set_option maxHeartbeats 5800000 in
/-- Attach a height to two disjoint cylinder ends with a compact
complement of their tails. It has compact bands, finitely many
critical points with distinct heights, and unchanged signed time
sufficiently far out on each end. -/
theorem exists_proper_twoEnded_morse_height
    (C : ProperCylindricalEnd (d := d) I P M) (D : ProperCylindricalEnd (d := d) I' P' M)
    (hDisj : Disjoint (C.region : Set M) D.region)
    (hCompact : ∀ t : ℝ, 0 < t → IsCompact (C.openTail t ∪ D.openTail t)ᶜ) :
    ∃ f : M → ℝ, ContMDiff (J (d + 1)) R ∞ f ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      (∀ x : C.region, 3 ≤ C.time x → f x.val = -C.time x) ∧
      (∀ x : D.region, 3 ≤ D.time x → f x.val = D.time x) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      ∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det := by
  let F (x : M) := D.height x - C.height x
  have hF : ContMDiff (J (d + 1)) R ∞ F := D.contMDiff_height.sub C.contMDiff_height
  have hLo (x : C.region) (hx : 2 ≤ C.time x) : F x.val = -C.time x := by
    have hn : x.val ∉ D.region := fun h => Set.disjoint_left.mp hDisj x.property h
    change D.height x.val - C.height x.val = _
    rw [D.height_zero_of_notMem_region _ hn, C.height_eq_time_of_two_le x hx, zero_sub]
  have hHi (x : D.region) (hx : 2 ≤ D.time x) : F x.val = D.time x := by
    have hn : x.val ∉ C.region := fun h => Set.disjoint_left.mp hDisj h x.property
    change D.height x.val - C.height x.val = _
    rw [C.height_zero_of_notMem_region _ hn, D.height_eq_time_of_two_le x hx, sub_zero]
  let K := (C.openTail 2 ∪ D.openTail 2)ᶜ
  let G := (C.closedTail 3 ∪ D.closedTail 3)ᶜ
  have hK : IsCompact K := hCompact 2 (by norm_num)
  have hG : IsOpen G := ((C.closed_tail 3 (by norm_num)).union (D.closed_tail 3 (by norm_num))).isOpen_compl
  have hKG : K ⊆ G := by
    intro x hx
    exact fun h => hx (h.elim (fun hl => Or.inl (C.closedTail_subset_openTail (by norm_num : (2 : ℝ) < 3) hl))
      (fun hu => Or.inr (D.closedTail_subset_openTail (by norm_num : (2 : ℝ) < 3) hu)))
  have hReg (x : M) (hx : x ∉ K) : mfderiv (J (d + 1)) R F x ≠ 0 := by
    rcases not_not.mp hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · refine C.mfderiv_ne_zero_of_eventually_scaled_time hF y (a := -1) (by norm_num) ?_
      have hTime : ∀ᶠ z in 𝓝 y, 2 < C.time z :=
        (isOpen_Ioi.preimage C.contMDiff_time.continuous).eventually_mem hy
      exact hTime.mono (fun z hz => (hLo z hz.le).trans (neg_one_mul _).symm)
    · refine D.mfderiv_ne_zero_of_eventually_scaled_time hF y (a := 1) one_ne_zero ?_
      have hTime : ∀ᶠ z in 𝓝 y, 2 < D.time z :=
        (isOpen_Ioi.preimage D.contMDiff_time.continuous).eventually_mem hy
      exact hTime.mono (fun z hz => (hHi z hz.le).trans (one_mul _).symm)
  obtain ⟨f, hf, hEq, hFin, hDistinct, hHess⟩ :=
    exists_relative_morse_height_of_compact_critical_region hF hK hG hKG hReg
  have hLo' (x : C.region) (hx : 3 ≤ C.time x) : f x.val = -C.time x :=
    (hEq (show x.val ∉ G from not_not.mpr (Or.inl ⟨x, hx, rfl⟩))).trans (hLo x (by linarith))
  have hHi' (x : D.region) (hx : 3 ≤ D.time x) : f x.val = D.time x :=
    (hEq (show x.val ∉ G from not_not.mpr (Or.inr ⟨x, hx, rfl⟩))).trans (hHi x (by linarith))
  refine ⟨f, hf, ?_, hLo', hHi', hFin, hDistinct, hHess⟩
  intro l u
  let T := max 3 (max (-l) u)
  have h₃ : 3 ≤ T := le_max_left _ _
  have hₗ : -l ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hᵤ : u ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  apply (hCompact T (by linarith)).of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
  intro x hx
  rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · have hy' : T < C.time y := hy
    have hl : l ≤ f y.val := hx.1
    rw [hLo' y (h₃.trans hy'.le)] at hl
    linarith
  · have hy' : T < D.time y := hy
    have hu : f y.val ≤ u := hx.2
    rw [hHi' y (h₃.trans hy'.le)] at hu
    linarith

end

end Uniruledness.AbelianCover

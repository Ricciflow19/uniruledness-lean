import Uniruledness.AbelianCover.RetractedSquareGrid
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.MetricSpace.Thickening

/-! A single compact set of Euclidean lifts gives finite generation
of the second homotopy group of a simply connected space. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

private abbrev Square := Fin 2 → I

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]

/-- A Euclidean square with constant boundary defines a based square
under a map continuous on its image. -/
def retractedSquareLoop {U : Set E} (r : E → M) (hr : ContinuousOn r U) (w : E)
    (f : C(Square, E)) (hf : range f ⊆ U) (hBoundary : ∀ z ∈ Cube.boundary (Fin 2), f z = w) :
    GenLoop (Fin 2) M (r w) :=
  ⟨⟨r ∘ f, hr.comp_continuous f.continuous (fun z => hf (mem_range_self z))⟩,
    fun z hz => congrArg r (hBoundary z hz)⟩

private def squareLinearSweep (f g : C(Square, E)) (z : I × Square) : E :=
  f z.2 + z.1.val • (g z.2 - f z.2)

private theorem continuous_squareLinearSweep (f g : C(Square, E)) :
    Continuous (squareLinearSweep f g) := by
  unfold squareLinearSweep
  exact (f.continuous.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul ((g.continuous.comp continuous_snd).sub (f.continuous.comp continuous_snd)))

private theorem squareLinearSweep_mem {K U : Set E} {δ : ℝ} (hKU : Metric.thickening δ K ⊆ U)
    (f g : C(Square, E)) (hf : range f ⊆ K) (hfg : ∀ z, ‖g z - f z‖ < δ) (z : I × Square) :
    squareLinearSweep f g z ∈ U := by
  apply hKU
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f z.2, hf (mem_range_self z.2), ?_⟩
  have h : ‖z.1.val‖ ≤ 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg z.1.property.1] using z.1.property.2
  rw [dist_eq_norm, squareLinearSweep, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (hfg _)

private theorem retractedSquareLoop_homotopicRel_squareGrid
    {U K : Set E} {δ : ℝ} (hKU : Metric.thickening δ K ⊆ U)
    (r : E → M) (hr : ContinuousOn r U) (w : E)
    (f : C(Square, E)) (hf : range f ⊆ K) (hfU : range f ⊆ U)
    (hBoundary : ∀ z ∈ Cube.boundary (Fin 2), f z = w)
    {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) × Fin (n + 1) → E) (hU : SquareGridAdmissible U v)
    (hwV : ∀ k, squareGridBoundaryVertex k → v k = w)
    (hfg : ∀ z : Square, ‖squareGridInterpolate n v (z 0, z 1) - f z‖ < δ) :
    (retractedSquareLoop r hr w f hfU hBoundary).val.HomotopicRel
      (retractedGridLoop hn r hr v hU w hwV).val (Cube.boundary (Fin 2)) := by
  let g : C(Square, E) := ⟨fun z => squareGridInterpolate n v (z 0, z 1),
    (continuous_squareGridInterpolate n v).comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  have hgb (z : Square) (hz : z ∈ Cube.boundary (Fin 2)) : g z = w := by
    apply squareGridInterpolate_eq_of_boundary hn v w hwV
    obtain ⟨i, hi⟩ := hz
    fin_cases i
    · exact hi.imp id Or.inl
    · exact Or.inr (Or.inr hi)
  refine ⟨{ toFun := r ∘ squareLinearSweep f g
            continuous_toFun := hr.comp_continuous (continuous_squareLinearSweep f g) (squareLinearSweep_mem hKU f g hf hfg)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    change r (f z + (0 : ℝ) • (g z - f z)) = r (f z)
    rw [zero_smul, add_zero]
  · intro z
    change r (f z + (1 : ℝ) • (g z - f z)) = r (g z)
    rw [one_smul, add_sub_cancel]
  · intro t z hz
    change r (f z + t.val • (g z - f z)) = r (f z)
    rw [hgb z hz, hBoundary z hz, sub_self, smul_zero, add_zero]

variable [SimplyConnectedSpace M]

/-- If all based squares have representatives lifted into the same
compact subset of a Euclidean neighborhood retraction, the second
homotopy group is finitely generated. -/
theorem secondHomotopy_fg_of_compact_retracted_lifts {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (r : E → M) (hr : ContinuousOn r U) {w : E} (hw : w ∈ K)
    (hLift : ∀ p : GenLoop (Fin 2) M (r w),
      ∃ (f : C(Square, E)) (hf : range f ⊆ K) (hb : ∀ z ∈ Cube.boundary (Fin 2), f z = w),
        p.val.HomotopicRel (retractedSquareLoop r hr w f (hf.trans hKU) hb).val (Cube.boundary (Fin 2))) :
    Group.FG (HomotopyGroup (Fin 2) M (r w)) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨T, _, hApprox⟩ := exists_finite_squareGrid_approximation_for_compact_image hK w hδ
  let S := retractedPatchClasses r hr (hKU hw) T
  refine Group.fg_iff.mpr ⟨S, eq_top_iff.mpr ?_, retractedPatchClasses_finite r hr (hKU hw) T⟩
  rintro q -
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  obtain ⟨f, hf, hb, hHp⟩ := hLift p
  let square (z : I × I) : Square := ![z.1, z.2]
  let f' : C(I × I, E) := f.comp ⟨square, by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩
  have hf' : range f' ⊆ K := fun _ ⟨z, hz⟩ => hz ▸ hf (mem_range_self (square z))
  have hB' (z : I × I) (hz : z ∈ unitSquareBoundary) : f' z = w := by
    change f (square z) = _
    apply hb
    rcases hz with h | h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
  obtain ⟨n₀, _, hn₀⟩ := hApprox f' hf' hB'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt n₀ (by decide : 1 < (2 : ℕ))
  let hn : 0 < (2 : ℕ) ^ m := pow_pos (by decide) m
  obtain ⟨v, hv, hwV, hfg⟩ := hn₀ _ hm.le
  have hvU : SquareGridAdmissible U v := by
    intro z
    apply hδU
    exact Metric.mem_thickening_iff.mpr ⟨f' z, hf' (mem_range_self z), by rw [dist_eq_norm]; exact hfg z⟩
  have hfg' (z : Square) : ‖squareGridInterpolate (2 ^ m) v (z 0, z 1) - f z‖ < δ := by
    have hz : square (z 0, z 1) = z := by
      funext i
      fin_cases i <;> rfl
    have h := hfg (z 0, z 1)
    change ‖squareGridInterpolate _ v _ - f (square (z 0, z 1))‖ < δ at h
    rwa [hz] at h
  have hHom := retractedSquareLoop_homotopicRel_squareGrid hδU r hr w f hf (hf.trans hKU) hb hn v hvU hwV hfg'
  have he : (Quotient.mk'' p : HomotopyGroup (Fin 2) M (r w)) =
      Quotient.mk'' (retractedGridLoop hn r hr v hvU w hwV) := Quotient.sound (hHp.trans hHom)
  exact (congrArg (fun q : HomotopyGroup (Fin 2) M (r w) => q ∈ Subgroup.closure S) he).mpr
    (retractedGrid_dyadicClass_mem r hr (hKU hw) T m v hvU hv hwV)

end

end Uniruledness.AbelianCover

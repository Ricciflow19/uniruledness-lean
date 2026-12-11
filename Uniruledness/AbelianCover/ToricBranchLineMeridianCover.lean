import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Uniruledness.AbelianCover.CommonPointOpenCoverLoops
import Uniruledness.AbelianCover.ConvexOpenCountableComplement
import Uniruledness.AbelianCover.ToricBranchLineRectangle

/-!
# A common-basepoint cover of the punctured transverse line
-/

namespace Uniruledness.AbelianCover

open Set Topology unitInterval

noncomputable section

private abbrev X := toricBranchLinePunctured

/-- Overlapping real intervals, each containing exactly one branch point. -/
def toricBranchLineMeridianInterval : Fin 4 → Set ℝ :=
  ![Iio (-5 / 2), Ioo (-7 / 2) (-5 / 4), Ioo (-7 / 4) (-1 / 4), Ioi (-3 / 4)]

private theorem toricBranchLineMeridianInterval_open (j : Fin 4) :
    IsOpen (toricBranchLineMeridianInterval j) := by
  fin_cases j
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioo
  · exact isOpen_Ioi

private theorem toricBranchLineMeridianInterval_convex (j : Fin 4) :
    Convex ℝ (toricBranchLineMeridianInterval j) := by
  fin_cases j
  · exact convex_Iio _
  · exact convex_Ioo _ _
  · exact convex_Ioo _ _
  · exact convex_Ioi _

private theorem toricBranchLineMeridianInterval_cover (x : ℝ) :
    ∃ j, x ∈ toricBranchLineMeridianInterval j := by
  by_cases h₀ : x < -3
  · refine ⟨0, ?_⟩
    change x < -5 / 2
    linarith
  by_cases h₁ : x < -3 / 2
  · refine ⟨1, ?_⟩
    change -7 / 2 < x ∧ x < -5 / 4
    constructor <;> linarith
  by_cases h₂ : x < -1 / 2
  · refine ⟨2, ?_⟩
    change -7 / 4 < x ∧ x < -1 / 4
    constructor <;> linarith
  · refine ⟨3, ?_⟩
    change -3 / 4 < x
    linarith

private def lowerHalfPlane : Set ℂ := Complex.im ⁻¹' Iio 0
private def verticalStrip (j : Fin 4) : Set ℂ := Complex.re ⁻¹' toricBranchLineMeridianInterval j
private def branchPoints : Set ℂ := range (fun j : Fin 4 => -toricBranchLineOffsets j)

/-- Each region contains the lower half plane and one vertical strip. -/
def toricBranchLineMeridianRegion (j : Fin 4) : Set ℂ := lowerHalfPlane ∪ verticalStrip j

def toricBranchLineMeridianOpen (j : Fin 4) : Set X :=
  Subtype.val ⁻¹' toricBranchLineMeridianRegion j

private theorem branchPoint_im (i : Fin 4) : (-toricBranchLineOffsets i).im = 0 := by
  fin_cases i <;> norm_num [toricBranchLineOffsets]

private theorem lowerHalfPlane_disjoint_branchPoints : Disjoint lowerHalfPlane branchPoints := by
  rw [Set.disjoint_left]
  rintro _ h ⟨i, rfl⟩
  change (-toricBranchLineOffsets i).im < 0 at h
  rw [branchPoint_im] at h
  exact (lt_irrefl (0 : ℝ)) h

private theorem branchPoints_compl_iff (z : ℂ) : z ∈ branchPointsᶜ ↔ ∀ i, z ≠ -toricBranchLineOffsets i := by
  simp [branchPoints, eq_comm]

set_option maxHeartbeats 7000000 in
/-- The meridian region indexed by a rectangle contains that rectangle's
puncture and no other puncture. -/
theorem toricBranchLineMeridianRegion_contains_branch_iff (j i : Fin 4) :
    -toricBranchLineOffsets i ∈ toricBranchLineMeridianRegion j ↔ i = Fin.rev j := by
  change ((-toricBranchLineOffsets i).im < 0 ∨
    (-toricBranchLineOffsets i).re ∈ toricBranchLineMeridianInterval j) ↔ _
  rw [branchPoint_im]
  fin_cases i <;> fin_cases j <;> norm_num [toricBranchLineOffsets, toricBranchLineMeridianInterval, Fin.rev]

private theorem verticalStrip_convex (j : Fin 4) : Convex ℝ (verticalStrip j) :=
  (toricBranchLineMeridianInterval_convex j).linear_preimage Complex.reCLM.toLinearMap

private theorem lowerHalfPlane_convex : Convex ℝ lowerHalfPlane :=
  (convex_Iio (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap

private theorem verticalStrip_isOpen (j : Fin 4) : IsOpen (verticalStrip j) :=
  (toricBranchLineMeridianInterval_open j).preimage Complex.continuous_re

private theorem lowerHalfPlane_isOpen : IsOpen lowerHalfPlane :=
  isOpen_Iio.preimage Complex.continuous_im

private def lowerLineCombination {a b : X} (t : I) : ℂ :=
  (1 - (t : ℝ)) • a.val + (t : ℝ) • b.val

private theorem lowerLineCombination_below {a b : X} (ha : a.val.im < 0) (hb : b.val.im < 0) (t : I) :
    @lowerLineCombination a b t ∈ lowerHalfPlane :=
  lowerHalfPlane_convex ha hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

/-- The straight path between two points below all four real punctures. -/
def toricBranchLineLowerStraightPath {a b : X} (ha : a.val.im < 0) (hb : b.val.im < 0) : Path a b where
  toFun t := ⟨lowerLineCombination (a := a) (b := b) t, (branchPoints_compl_iff _).mp
    (fun h => Set.disjoint_left.mp lowerHalfPlane_disjoint_branchPoints (lowerLineCombination_below ha hb t) h)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold lowerLineCombination
    fun_prop
  source' := by apply Subtype.ext; simp [lowerLineCombination]
  target' := by apply Subtype.ext; simp [lowerLineCombination]

theorem toricBranchLineLowerStraightPath_below {a b : X} (ha : a.val.im < 0) (hb : b.val.im < 0) (t : I) :
    (toricBranchLineLowerStraightPath ha hb t).val.im < 0 :=
  lowerLineCombination_below ha hb t

theorem toricBranchLineMeridianRegion_isOpen (j : Fin 4) :
    IsOpen (toricBranchLineMeridianRegion j) :=
  lowerHalfPlane_isOpen.union (verticalStrip_isOpen j)

/-- The branch point in each region is a center of star convexity. -/
theorem toricBranchLineMeridianRegion_starConvex (j : Fin 4) :
    StarConvex ℝ (-toricBranchLineOffsets (Fin.rev j)) (toricBranchLineMeridianRegion j) := by
  let c := -toricBranchLineOffsets (Fin.rev j)
  have hc : c ∈ verticalStrip j := by
    have h := (toricBranchLineMeridianRegion_contains_branch_iff j (Fin.rev j)).mpr rfl
    rcases h with h | h
    · change c.im < 0 at h
      rw [show c.im = 0 from branchPoint_im _] at h
      exact (lt_irrefl _ h).elim
    · exact h
  intro z hz a b ha hb hab
  change a • c + b • z ∈ lowerHalfPlane ∪ verticalStrip j
  rcases hz with hz | hz
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · have ha1 : a = 1 := by linarith
      exact Or.inr (by simpa [ha1, ← hb0] using hc)
    · left
      change z.im < 0 at hz
      change Complex.imCLM (a • c + b • z) < 0
      rw [map_add, map_smul, map_smul]
      change a * c.im + b * z.im < 0
      rw [show c.im = 0 from branchPoint_im _, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hb0 hz
  · exact Or.inr (verticalStrip_convex j hc hz ha hb hab)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
/-- Any two members of this cover have path-connected overlap. -/
theorem toricBranchLineMeridianOpen_overlap_pathConnected (i j : Fin 4) :
    IsPathConnected (toricBranchLineMeridianOpen i ∩ toricBranchLineMeridianOpen j) := by
  let S := verticalStrip i ∩ verticalStrip j
  have hImage : (Subtype.val : X → ℂ) '' (toricBranchLineMeridianOpen i ∩ toricBranchLineMeridianOpen j) =
      lowerHalfPlane ∪ (S \ branchPoints) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hi, hj⟩, rfl⟩
      change w.val ∈ lowerHalfPlane ∪ verticalStrip i at hi
      change w.val ∈ lowerHalfPlane ∪ verticalStrip j at hj
      rcases hi with hi | hi
      · exact Or.inl hi
      rcases hj with hj | hj
      · exact Or.inl hj
      exact Or.inr ⟨⟨hi, hj⟩, (branchPoints_compl_iff _).mpr w.property⟩
    · rintro (h | ⟨h, hn⟩)
      · exact ⟨⟨z, (branchPoints_compl_iff _).mp
          (fun hz => Set.disjoint_left.mp lowerHalfPlane_disjoint_branchPoints h hz)⟩,
          ⟨Or.inl h, Or.inl h⟩, rfl⟩
      · exact ⟨⟨z, (branchPoints_compl_iff _).mp hn⟩, ⟨Or.inr h.1, Or.inr h.2⟩, rfl⟩
  have hInd : IsInducing (Subtype.val : X → ℂ) := ⟨rfl⟩
  apply hInd.isPathConnected_iff.mpr
  rw [hImage]
  have hLower := lowerHalfPlane_convex.isPathConnected
    ⟨-Complex.I, by change (-Complex.I).im < 0; simp⟩
  by_cases hS : S.Nonempty
  · have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    have hFinite : branchPoints.Finite := finite_range _
    have hPath : IsPathConnected (S \ branchPoints) :=
      convex_isOpen_sdiff_countable_isPathConnected hRank
        ((verticalStrip_convex i).inter (verticalStrip_convex j))
        ((verticalStrip_isOpen i).inter (verticalStrip_isOpen j)) hS hFinite.countable
    apply hLower.union hPath
    obtain ⟨z, hz⟩ := hS
    let w := toricBranchLineRectPoint z.re (-1)
    have hw : w ∈ lowerHalfPlane := by
      change w.im < 0
      simp [w]
    have hwS : w ∈ S := by
      change w.re ∈ toricBranchLineMeridianInterval i ∧ w.re ∈ toricBranchLineMeridianInterval j
      change z.re ∈ toricBranchLineMeridianInterval i ∧ z.re ∈ toricBranchLineMeridianInterval j at hz
      simpa [w] using hz
    exact ⟨w, hw, hwS, fun h => Set.disjoint_left.mp lowerHalfPlane_disjoint_branchPoints hw h⟩
  · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    simpa only [hEmpty, empty_sdiff, union_empty] using hLower

/-- At any point below the real axis, loops contained in individual meridian
regions generate the group of the punctured transverse line. -/
theorem toricBranchLineMeridianOpen_loops_generate (o : X) (ho : o.val.im < 0) :
    Subgroup.closure (commonPointOpenCoverLoops toricBranchLineMeridianOpen o) = ⊤ := by
  refine fundamentalGroup_closure_eq_top_of_commonPoint_openCover toricBranchLineMeridianOpen
    ?_ ?_ toricBranchLineMeridianOpen_overlap_pathConnected o ?_
  · intro i
    exact (lowerHalfPlane_isOpen.union (verticalStrip_isOpen i)).preimage continuous_subtype_val
  · intro z
    obtain ⟨j, hj⟩ := toricBranchLineMeridianInterval_cover z.val.re
    exact ⟨j, Or.inr hj⟩
  · intro _
    exact Or.inl ho

end

end Uniruledness.AbelianCover

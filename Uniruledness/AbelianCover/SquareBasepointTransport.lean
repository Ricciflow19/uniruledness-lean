import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Order.ProjIcc

/-! An explicit collar on the square changes the basepoint of a
two-dimensional loop along a path. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped Topology unitInterval

noncomputable section

private abbrev Square := Fin 2 → I

private def clampI (x : ℝ) : I := projIcc 0 1 zero_le_one x

private theorem continuous_clampI : Continuous clampI := continuous_projIcc (h := zero_le_one)

private theorem clampI_zero : clampI 0 = 0 := projIcc_left _

private theorem clampI_one : clampI 1 = 1 := projIcc_right _

private theorem clampI_val (x : I) : clampI x.val = x := projIcc_val _ x

private def squarePad (t : I) (z : Square) : Square :=
  fun i => clampI ((1 + t.val) * (z i).val - t.val / 2)

private theorem continuous_squarePad : Continuous (fun z : I × Square => squarePad z.1 z.2) := by
  apply continuous_pi
  intro i
  exact continuous_clampI.comp (by fun_prop)

private theorem squarePad_zero (z : Square) : squarePad 0 z = z := by
  funext i
  change clampI ((1 + (0 : ℝ)) * (z i).val - 0 / 2) = z i
  simpa only [add_zero, one_mul, zero_div, sub_zero] using clampI_val (z i)

private theorem squarePad_mem_boundary (t : I) {z : Square} (hz : z ∈ Cube.boundary (Fin 2)) :
    squarePad t z ∈ Cube.boundary (Fin 2) := by
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · left
    change clampI ((1 + t.val) * (z i).val - t.val / 2) = 0
    rw [hi]
    exact projIcc_of_le_left zero_le_one (by have ht := t.property.1; change (1 + t.val) * 0 - t.val / 2 ≤ 0; nlinarith)
  · right
    change clampI ((1 + t.val) * (z i).val - t.val / 2) = 1
    rw [hi]
    exact projIcc_of_right_le zero_le_one (by have ht := t.property.1; change 1 ≤ (1 + t.val) * 1 - t.val / 2; nlinarith)

private def squareCollarDepth (z : Square) : ℝ :=
  4 * min (min (z 0).val (1 - (z 0).val)) (min (z 1).val (1 - (z 1).val))

private theorem continuous_squareCollarDepth : Continuous squareCollarDepth := by
  unfold squareCollarDepth
  fun_prop

private theorem squareCollarDepth_zero_of_boundary {z : Square} (hz : z ∈ Cube.boundary (Fin 2)) :
    squareCollarDepth z = 0 := by
  obtain ⟨i, hi⟩ := hz
  have h₀ : 0 ≤ min (z 0).val (1 - (z 0).val) :=
    le_min (z 0).property.1 (sub_nonneg.mpr (z 0).property.2)
  have h₁ : 0 ≤ min (z 1).val (1 - (z 1).val) :=
    le_min (z 1).property.1 (sub_nonneg.mpr (z 1).property.2)
  fin_cases i
  · change z 0 = 0 ∨ z 0 = 1 at hi
    have he : min (z 0).val (1 - (z 0).val) = 0 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    simp only [squareCollarDepth, he, min_eq_left h₁, mul_zero]
  · change z 1 = 0 ∨ z 1 = 1 at hi
    have he : min (z 1).val (1 - (z 1).val) = 0 := by
      rcases hi with h | h <;> rw [h] <;> norm_num
    simp only [squareCollarDepth, he, min_eq_right h₀, mul_zero]

private theorem squarePad_one_mem_boundary_of_depth_le {z : Square}
    (hz : squareCollarDepth z ≤ 1) : squarePad 1 z ∈ Cube.boundary (Fin 2) := by
  unfold squareCollarDepth at hz
  have h : min (min (z 0).val (1 - (z 0).val)) (min (z 1).val (1 - (z 1).val)) ≤ 1 / 4 := by
    linarith
  rw [min_le_iff, min_le_iff, min_le_iff] at h
  have hL (i : Fin 2) (hi : (z i).val ≤ 1 / 4) : squarePad 1 z i = 0 :=
    projIcc_of_le_left zero_le_one (by change (1 + (1 : ℝ)) * (z i).val - 1 / 2 ≤ 0; linarith)
  have hR (i : Fin 2) (hi : 1 - (z i).val ≤ 1 / 4) : squarePad 1 z i = 1 :=
    projIcc_of_right_le zero_le_one (by change 1 ≤ (1 + (1 : ℝ)) * (z i).val - 1 / 2; linarith)
  rcases h with (h | h) | (h | h)
  · exact ⟨0, Or.inl (hL 0 h)⟩
  · exact ⟨0, Or.inr (hR 0 h)⟩
  · exact ⟨1, Or.inl (hL 1 h)⟩
  · exact ⟨1, Or.inr (hR 1 h)⟩

variable {M : Type*} [TopologicalSpace M] {x y : M}

private def squareRebaseMap (g : GenLoop (Fin 2) M y) (γ : Path x y) (z : Square) : M :=
  if 1 ≤ squareCollarDepth z then g (squarePad 1 z)
  else γ (clampI (squareCollarDepth z))

private theorem continuous_squareRebaseMap (g : GenLoop (Fin 2) M y) (γ : Path x y) :
    Continuous (squareRebaseMap g γ) := by
  change Continuous (fun z => if (1 : ℝ) ≤ squareCollarDepth z then g (squarePad 1 z)
    else γ (clampI (squareCollarDepth z)))
  have hg : Continuous (fun z : Square => g (squarePad 1 z)) :=
    g.val.continuous.comp (continuous_squarePad.comp (continuous_const.prodMk continuous_id))
  have hp := γ.continuous.comp (continuous_clampI.comp continuous_squareCollarDepth)
  refine hg.if_le hp (continuous_const : Continuous (fun _ : Square => (1 : ℝ)))
    continuous_squareCollarDepth ?_
  intro z h
  rw [← h, clampI_one, γ.target]
  exact GenLoop.boundary g _ (squarePad_one_mem_boundary_of_depth_le h.ge)

/-- Change the basepoint of a square loop by padding the square with
a collar that follows the chosen path. -/
def squareRebase (g : GenLoop (Fin 2) M y) (γ : Path x y) : GenLoop (Fin 2) M x :=
  ⟨⟨squareRebaseMap g γ, continuous_squareRebaseMap g γ⟩, fun z hz => by
    change squareRebaseMap g γ z = x
    simp [squareRebaseMap, squareCollarDepth_zero_of_boundary hz, clampI_zero, γ.source]⟩

set_option maxHeartbeats 4300000 in
/-- If a homotopy of square maps moves the entire boundary along one
path, its two endpoint loops agree after rebasing along that path. -/
theorem squareRebase_homotopicRel_of_boundary_sweep
    (f : GenLoop (Fin 2) M x) (g : GenLoop (Fin 2) M y)
    (γ : Path x y) (H : f.val.Homotopy g.val)
    (hH : ∀ t z, z ∈ Cube.boundary (Fin 2) → H (t, z) = γ t) :
    f.val.HomotopicRel (squareRebase g γ).val (Cube.boundary (Fin 2)) := by
  let f' : C(Square, M) := ⟨fun z => f (squarePad 1 z),
    f.val.continuous.comp (continuous_squarePad.comp (continuous_const.prodMk continuous_id))⟩
  have hPad : f.val.HomotopicRel f' (Cube.boundary (Fin 2)) := by
    refine ⟨{ toFun := fun z => f (squarePad z.1 z.2)
              continuous_toFun := f.val.continuous.comp continuous_squarePad
              map_zero_left := fun z => congrArg f (squarePad_zero z)
              map_one_left := fun _ => rfl
              prop' := fun t z hz => (GenLoop.boundary f _ (squarePad_mem_boundary t hz)).trans
                (GenLoop.boundary f z hz).symm }⟩
  apply hPad.trans
  let K (z : I × Square) : I × Square :=
    (clampI (min z.1.val (squareCollarDepth z.2)), squarePad 1 z.2)
  have hK : Continuous K :=
    (continuous_clampI.comp ((continuous_subtype_val.comp continuous_fst).min
      (continuous_squareCollarDepth.comp continuous_snd))).prodMk
      (continuous_squarePad.comp (continuous_const.prodMk continuous_snd))
  have hDepth (z : Square) : 0 ≤ squareCollarDepth z := by
    unfold squareCollarDepth
    exact mul_nonneg (by norm_num) (le_min
      (le_min (z 0).property.1 (sub_nonneg.mpr (z 0).property.2))
      (le_min (z 1).property.1 (sub_nonneg.mpr (z 1).property.2)))
  refine ⟨{
    toFun := H ∘ K
    continuous_toFun := H.continuous.comp hK
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
    prop' := fun t z hz => ?_ }⟩
  · change H (clampI (min 0 (squareCollarDepth z)), squarePad 1 z) = f (squarePad 1 z)
    rw [min_eq_left (hDepth z), clampI_zero, H.apply_zero]
    rfl
  · change H (clampI (min 1 (squareCollarDepth z)), squarePad 1 z) = squareRebaseMap g γ z
    by_cases hz : 1 ≤ squareCollarDepth z
    · rw [min_eq_left hz, clampI_one, H.apply_one, squareRebaseMap, ite_eq_left hz]
      rfl
    · rw [min_eq_right (le_of_not_ge hz), hH _ _ (squarePad_one_mem_boundary_of_depth_le (le_of_not_ge hz)),
        squareRebaseMap, ite_eq_right hz]
  · change H (clampI (min t.val (squareCollarDepth z)), squarePad 1 z) = f (squarePad 1 z)
    rw [squareCollarDepth_zero_of_boundary hz, min_eq_right t.property.1, clampI_zero, H.apply_zero]
    rfl

set_option maxHeartbeats 3800000 in
/-- Rebasing a square loop only depends on the fixed-endpoint
homotopy class of the path. -/
theorem squareRebase_homotopicRel_of_path_homotopy
    (g : GenLoop (Fin 2) M y) {γ δ : Path x y} (H : γ.Homotopy δ) :
    (squareRebase g γ).val.HomotopicRel (squareRebase g δ).val (Cube.boundary (Fin 2)) := by
  let R (z : I × Square) := if 1 ≤ squareCollarDepth z.2 then g (squarePad 1 z.2)
    else H (z.1, clampI (squareCollarDepth z.2))
  have hG : Continuous (fun z : I × Square => g (squarePad 1 z.2)) :=
    g.val.continuous.comp (continuous_squarePad.comp (continuous_const.prodMk continuous_snd))
  have hH : Continuous (fun z : I × Square => H (z.1, clampI (squareCollarDepth z.2))) :=
    H.continuous.comp (continuous_fst.prodMk (continuous_clampI.comp (continuous_squareCollarDepth.comp continuous_snd)))
  have hR : Continuous R := hG.if_le hH continuous_const (continuous_squareCollarDepth.comp continuous_snd) (by
    intro z h
    have hs : g (squarePad 1 z.2) = y := GenLoop.boundary g _
      (squarePad_one_mem_boundary_of_depth_le h.ge)
    rw [← h, clampI_one, H.target]
    exact hs)
  refine ⟨{
    toFun := R
    continuous_toFun := hR
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
    prop' := fun t z hz => ?_ }⟩
  · change R (0, z) = squareRebaseMap g γ z
    simp only [R, H.apply_zero, squareRebaseMap, Path.coe_toContinuousMap]
  · change R (1, z) = squareRebaseMap g δ z
    simp only [R, H.apply_one, squareRebaseMap, Path.coe_toContinuousMap]
  · change R (t, z) = squareRebase g γ z
    rw [GenLoop.boundary (squareRebase g γ) z hz]
    simp [R, squareCollarDepth_zero_of_boundary hz, clampI_zero, H.source]

end

end Uniruledness.AbelianCover

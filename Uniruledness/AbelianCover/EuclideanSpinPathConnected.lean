import Uniruledness.AbelianCover.EuclideanSpinCompact
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-! Every Euclidean Spin element in dimension at least two can be
joined to the identity through Spin elements. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev Sphere := sphere (0 : E) 1

local instance euclideanSpinPathConnectedNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinPathConnectedNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E
local instance euclideanSpinPathConnectedContinuousMul : ContinuousMul (A E) := euclideanClifford_continuousMul E
local instance euclideanSpinPathConnectedTopologicalGroup : IsTopologicalGroup (S E) := euclideanSpin_isTopologicalGroup

private theorem unitWord_mem_spin (l : List (Sphere (E := E))) (hl : Even l.length) :
    cliffordUnitWord l ∈ S E := by
  obtain ⟨a, ha, _⟩ := euclideanUnitReflection_list_spin_lift l hl
  rw [← show a.val = cliffordUnitWord l from ha]
  exact a.property

private def spinPair (u v : Sphere (E := E)) : S E :=
  ⟨cliffordUnitWord [u, v], unitWord_mem_spin _ (show Even 2 by decide)⟩

private theorem spinPair_neg_right (u : Sphere (E := E)) : spinPair u (-u) = 1 := by
  apply Subtype.ext
  change ι (negativeInnerProductForm E) (u : E) *
    (ι (negativeInnerProductForm E) (-u : E) * 1) = 1
  rw [mul_one, map_neg, mul_neg, ι_sq_scalar, negativeInnerProductForm_apply,
    norm_eq_of_mem_sphere u, one_pow, map_neg, map_one, neg_neg]

private theorem joined_one_spinPair [PathConnectedSpace (Sphere (E := E))]
    (u v : Sphere (E := E)) : Joined (1 : S E) (spinPair u v) := by
  let f (w : Sphere (E := E)) := spinPair u w
  have hF : Continuous f := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun w : Sphere (E := E) =>
      ι (negativeInnerProductForm E) (u : E) * (ι (negativeInnerProductForm E) (w : E) * 1))
    exact continuous_const.mul
      ((((ι (negativeInnerProductForm E)).continuous_of_finiteDimensional).comp continuous_subtype_val).mul
        continuous_const)
  have hPath := (PathConnectedSpace.joined (-u) v).map hF
  simpa only [f, spinPair_neg_right] using hPath

private theorem joined_one_spinWord [PathConnectedSpace (Sphere (E := E))]
    (l : List (Sphere (E := E))) (hl : Even l.length) :
    Joined (1 : S E) ⟨cliffordUnitWord l, unitWord_mem_spin l hl⟩ := by
  induction l using List.twoStepInduction with
  | nil => exact Joined.refl _
  | singleton v => simp at hl
  | cons_cons u v l ih _ =>
    have hl' : Even l.length := by simpa [Nat.even_add] using hl
    have hEq : spinPair u v * (⟨cliffordUnitWord l, unitWord_mem_spin l hl'⟩ : S E) =
        ⟨cliffordUnitWord (u :: v :: l), unitWord_mem_spin _ hl⟩ := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, show (spinPair u v).val = cliffordUnitWord [u, v] from rfl,
        ← cliffordUnitWord_append]
      rfl
    have h := (joined_one_spinPair u v).mul (ih hl')
    rwa [one_mul, hEq] at h

/-- In Euclidean dimension at least two, the Spin group is path
connected. -/
theorem euclideanSpin_pathConnectedSpace
    (hE : 1 < Module.rank ℝ E) (u : Sphere (E := E)) : PathConnectedSpace (S E) := by
  let : PathConnectedSpace (Sphere (E := E)) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hE (0 : E) (by norm_num))
  have hn : (spinPair u u).val = (-1 : A E) := by
    change ι (negativeInnerProductForm E) (u : E) *
      (ι (negativeInnerProductForm E) (u : E) * 1) = -1
    rw [mul_one, ι_sq_scalar, negativeInnerProductForm_apply, norm_eq_of_mem_sphere u,
      one_pow, map_neg, map_one]
  have hOne (a : S E) : Joined (1 : S E) a := by
    obtain ⟨l, hl, ha⟩ := cliffordSpin_exists_even_unitWord a
    let w : S E := ⟨cliffordUnitWord l, unitWord_mem_spin l hl⟩
    have hw : Joined (1 : S E) w := joined_one_spinWord l hl
    rcases ha with h | h
    · exact (Subtype.ext h : a = w).symm ▸ hw
    · have hEq : spinPair u u * w = a := by
        apply Subtype.ext
        change (spinPair u u).val * cliffordUnitWord l = a.val
        rw [hn, h, neg_one_mul]
      have hPath := (joined_one_spinPair u u).mul hw
      rwa [one_mul, hEq] at hPath
  exact ⟨⟨1⟩, fun a b => (hOne a).symm.trans (hOne b)⟩

end

end Uniruledness.AbelianCover

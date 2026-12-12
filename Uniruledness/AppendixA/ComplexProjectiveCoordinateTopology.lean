import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Projectivization

/-!
# The complex coordinate charts of projective space in its quotient topology
-/

namespace Uniruledness.AppendixA

open Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

private abbrev V := I → ℂ
private abbrev J (i : I) := {j : I // j ≠ i}
private abbrev Vec := {v : V (I := I) // v ≠ 0}

/-- The normalized homogeneous vector of an affine chart point. -/
def complexProjectiveChartVector (i : I) (z : J i → ℂ) (j : I) : ℂ :=
  if h : j = i then 1 else z ⟨j, h⟩

private theorem chartVector_one (i : I) (z : J i → ℂ) : complexProjectiveChartVector i z i = 1 := by
  simp [complexProjectiveChartVector]

private theorem chartVector_ne_zero (i : I) (z : J i → ℂ) : complexProjectiveChartVector i z ≠ 0 := by
  intro h
  exact one_ne_zero ((chartVector_one i z).symm.trans (congrFun h i))

/-- The complex affine chart obtained by normalizing coordinate (i) to one. -/
def complexProjectiveCoordinateMap (i : I) (z : J i → ℂ) : ℙ ℂ (V (I := I)) :=
  Projectivization.mk ℂ (complexProjectiveChartVector i z) (chartVector_ne_zero i z)

private def ratios (i : I) (v : V (I := I)) (j : J i) : ℂ := v j.val / v i

private theorem chartVector_ratios (i : I) (z : J i → ℂ) : ratios i (complexProjectiveChartVector i z) = z := by
  funext j
  rw [ratios, chartVector_one, div_one, complexProjectiveChartVector, dif_neg j.property]

private theorem ratios_chartVector (i : I) (v : V (I := I)) (h : v i ≠ 0) :
    v i • complexProjectiveChartVector i (ratios i v) = v := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [chartVector_one, Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul, complexProjectiveChartVector, hj, ratios, h, mul_comm (v i)]

private theorem complexProjectiveCoordinateMap_injective (i : I) :
    Function.Injective (complexProjectiveCoordinateMap i) := by
  intro z w h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have hOne : (1 : ℂ) = a := by
    have hAt := congrFun ha i
    simpa only [Pi.smul_apply, smul_eq_mul, chartVector_one, mul_one] using hAt.symm
  rw [← hOne, one_smul] at ha
  exact (chartVector_ratios i z).symm.trans
    ((congrArg (ratios i) ha.symm).trans (chartVector_ratios i w))

private theorem complexProjectiveCoordinateMap_continuous (i : I) :
    Continuous (complexProjectiveCoordinateMap i) := by
  apply Projectivization.continuous_mk _ (chartVector_ne_zero i)
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · simp only [complexProjectiveChartVector, dif_pos hj]
    exact continuous_const
  · simp only [complexProjectiveChartVector, dif_neg hj]
    exact continuous_apply _

private abbrev D (i : I) := {v : Vec (I := I) | v.val i ≠ 0}

private theorem D_open (i : I) : IsOpen (D i) :=
  isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

private theorem ratios_continuous (i : I) :
    Continuous (fun v : D i => ratios i v.val.val) := by
  apply continuous_pi
  intro j
  exact (((continuous_apply j.val).comp continuous_subtype_val).comp continuous_subtype_val).div
    (((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val) (fun v => v.property)

set_option backward.isDefEq.respectTransparency false in
private theorem complexProjectiveCoordinateMap_open (i : I) :
    IsOpenMap (complexProjectiveCoordinateMap i) := by
  intro U hU
  let W : Set (D i) := (fun v : D i => ratios i v.val.val) ⁻¹' U
  have hW : IsOpen W := hU.preimage (ratios_continuous i)
  have hImg : complexProjectiveCoordinateMap i '' U =
      Projectivization.mk' ℂ '' (Subtype.val '' W) := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      let v : Vec (I := I) := ⟨complexProjectiveChartVector i z, chartVector_ne_zero i z⟩
      let w : D i := ⟨v, by change complexProjectiveChartVector i z i ≠ 0; rw [chartVector_one]; exact one_ne_zero⟩
      refine ⟨v, ⟨w, ?_, rfl⟩, rfl⟩
      change ratios i (complexProjectiveChartVector i z) ∈ U
      simpa only [chartVector_ratios] using hz
    · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨ratios i w.val.val, hw, ?_⟩
      exact ((Projectivization.mk_eq_mk_iff' ℂ w.val.val _ _ _).mpr
        ⟨w.val.val i, ratios_chartVector i w.val.val w.property⟩).symm
  rw [hImg]
  exact Projectivization.isOpenMap_mk' _ ((D_open i).isOpenMap_subtype_val _ hW)

/-- Each normalized affine chart is an open embedding in the quotient topology. -/
theorem complexProjectiveCoordinateMap_isOpenEmbedding (i : I) :
    IsOpenEmbedding (complexProjectiveCoordinateMap i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (complexProjectiveCoordinateMap_continuous i) (complexProjectiveCoordinateMap_injective i)
    (complexProjectiveCoordinateMap_open i)

/-- Normalizing at a nonzero homogeneous coordinate recovers the
given projective point. -/
theorem complexProjectiveCoordinateMap_normalize (q : ℙ ℂ (V (I := I)))
    (i : I) (hi : q.rep i ≠ 0) :
    complexProjectiveCoordinateMap i (fun j : J i => q.rep j.val / q.rep i) = q := by
  exact ((Projectivization.mk_eq_mk_iff' ℂ q.rep _ q.rep_ne_zero _).mpr
    ⟨q.rep i, ratios_chartVector i q.rep hi⟩).symm.trans (Projectivization.mk_rep q)

/-- Every projective point with a nonzero coordinate belongs to the
corresponding normalized affine chart. -/
theorem complexProjectiveCoordinateMap_exists_of_rep_ne_zero (q : ℙ ℂ (V (I := I)))
    (i : I) (hi : q.rep i ≠ 0) :
    ∃ z : J i → ℂ, complexProjectiveCoordinateMap i z = q :=
  ⟨_, complexProjectiveCoordinateMap_normalize q i hi⟩

/-- The affine charts jointly cover the ordinary complex projectivization. -/
theorem complexProjectiveCoordinateMap_exists (q : ℙ ℂ (V (I := I))) :
    ∃ (i : I) (z : J i → ℂ), complexProjectiveCoordinateMap i z = q := by
  have h : ∃ i : I, q.rep i ≠ 0 := by
    by_contra! hn
    exact q.rep_ne_zero (funext hn)
  obtain ⟨i, hi⟩ := h
  obtain ⟨z, hz⟩ := complexProjectiveCoordinateMap_exists_of_rep_ne_zero q i hi
  exact ⟨i, z, hz⟩

end

end Uniruledness.AppendixA

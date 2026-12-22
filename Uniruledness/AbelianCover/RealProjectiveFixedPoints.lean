import Uniruledness.AbelianCover.ComplexProjectiveConjugation
import Uniruledness.AppendixA.ComplexProjectiveCompactness
import Uniruledness.AppendixA.ComplexSegreTopology

/-!
# Ordinary real projective points as the real locus of complex projective space
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "R" => (I → ℝ)
local notation "C" => (I → ℂ)
local notation "P" => (ℙ ℂ C)

local instance : T2Space P := complexProjectivization_t2Space I
local instance : CompactSpace P := complexProjectivization_compactSpace I

/-- The ordinary real projective locus inside the complex projectivization. -/
def realProjectivePoints (I : Type) : Set (ℙ ℂ (I → ℂ)) :=
  {q | complexProjectiveConjugation q = q}

omit [Fintype I] [DecidableEq I] in
theorem realProjectivePoints_isClosed : IsClosed (realProjectivePoints I) :=
  isClosed_eq complexProjectiveConjugation_continuous continuous_id

instance realProjectivePoints_compactSpace : CompactSpace (realProjectivePoints I) :=
  isCompact_iff_compactSpace.mp realProjectivePoints_isClosed.isCompact

private def complexifyRealVector (x : R) : C := fun i => (x i : ℂ)

omit [Fintype I] [DecidableEq I] in
private theorem complexifyRealVector_ne_zero (x : R) (hx : x ≠ 0) : complexifyRealVector x ≠ 0 := by
  intro h
  apply hx
  funext i
  apply Complex.ofReal_injective
  exact congrFun h i

/-- A nonzero real homogeneous vector defines a point of the fixed projective locus. -/
def realProjectivePoint (x : R) (hx : x ≠ 0) : realProjectivePoints I :=
  ⟨Projectivization.mk ℂ (complexifyRealVector x) (complexifyRealVector_ne_zero x hx), by
    change complexProjectiveConjugation (Projectivization.mk ℂ (complexifyRealVector x) _) = _
    rw [complexProjectiveConjugation_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by
      rw [one_smul]
      funext i
      simp [complexifyRealVector]⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- Two real homogeneous vectors give the same fixed point exactly when
they differ by a real scalar. -/
theorem realProjectivePoint_eq_iff (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) :
    realProjectivePoint x hx = realProjectivePoint y hy ↔ ∃ a : ℝ, a • y = x := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h'
    refine ⟨a.re, funext fun k => ?_⟩
    have hk : a * (y k : ℂ) = (x k : ℂ) := congrFun ha k
    have hRe := congrArg Complex.re hk
    simpa [Complex.mul_re] using hRe
  · rintro ⟨a, ha⟩
    apply Subtype.ext
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(a : ℂ), by
      funext i
      have h := congrFun ha i
      change a * y i = x i at h
      change (a : ℂ) * (y i : ℂ) = (x i : ℂ)
      rw [← Complex.ofReal_mul, h]⟩

omit [Fintype I] [DecidableEq I] in
/-- All real homogeneous projective coordinate maps have continuous image
in the inherited topology. -/
theorem continuous_realProjectivePoint {X : Type*} [TopologicalSpace X] (f : X → R)
    (hf : Continuous f) (hNZ : ∀ x, f x ≠ 0) :
    Continuous (fun x => realProjectivePoint (f x) (hNZ x)) := by
  have h : Continuous (fun x => complexifyRealVector (f x)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hf)
  exact (Projectivization.continuous_mk h (fun x => complexifyRealVector_ne_zero (f x) (hNZ x))).subtype_mk _

def realProjectiveChartVector (i : I) (z : {j : I // j ≠ i} → ℝ) : R :=
  fun j => if h : j = i then 1 else z ⟨j, h⟩

omit [Fintype I] in
@[simp] theorem realProjectiveChartVector_pivot (i : I) (z : {j : I // j ≠ i} → ℝ) :
    realProjectiveChartVector i z i = 1 := by simp [realProjectiveChartVector]

omit [Fintype I] in
theorem realProjectiveChartVector_ne_zero (i : I) (z : {j : I // j ≠ i} → ℝ) :
    realProjectiveChartVector i z ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa only [realProjectiveChartVector_pivot, Pi.zero_apply] using congrFun h i)

/-- The real normalized affine projective chart, specified by a unit pivot. -/
def realProjectiveCoordinateMap (i : I) (z : {j : I // j ≠ i} → ℝ) : realProjectivePoints I :=
  realProjectivePoint (realProjectiveChartVector i z) (realProjectiveChartVector_ne_zero i z)

theorem realProjectiveCoordinateMap_coe (i : I) (z : {j : I // j ≠ i} → ℝ) :
    (realProjectiveCoordinateMap i z).val = complexProjectiveCoordinateMap i (fun k => (z k : ℂ)) := by
  unfold realProjectiveCoordinateMap complexProjectiveCoordinateMap
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  funext j
  by_cases hj : j = i <;> simp [complexProjectiveChartVector, realProjectiveChartVector, complexifyRealVector, hj]

/-- The fixed projective points are covered by the normalized real coordinate charts. -/
theorem realProjectiveCoordinateMap_exists (q : realProjectivePoints I) :
    ∃ (i : I) (z : {j : I // j ≠ i} → ℝ), realProjectiveCoordinateMap i z = q := by
  obtain ⟨i, z, hz⟩ := complexProjectiveCoordinateMap_exists q.val
  have hReal : complexProjectiveConjugation (complexProjectiveCoordinateMap i z) = complexProjectiveCoordinateMap i z := by
    rw [hz]
    exact q.property
  rw [complexProjectiveConjugation_coordinate] at hReal
  have hZ := (complexProjectiveCoordinateMap_isOpenEmbedding i).injective hReal
  have hzR (j : {k : I // k ≠ i}) : ((z j).re : ℂ) = z j := Complex.conj_eq_iff_re.mp (congrFun hZ j)
  refine ⟨i, fun k => (z k).re, Subtype.ext ?_⟩
  rw [realProjectiveCoordinateMap_coe, show (fun k => ((z k).re : ℂ)) = z from funext hzR]
  exact hz

/-- Every fixed projective point admits a nonzero real homogeneous representative. -/
theorem realProjectivePoint_exists_rep (q : realProjectivePoints I) :
    ∃ (x : R) (hx : x ≠ 0), realProjectivePoint x hx = q := by
  obtain ⟨i, z, hz⟩ := realProjectiveCoordinateMap_exists q
  exact ⟨realProjectiveChartVector i z, realProjectiveChartVector_ne_zero i z, hz⟩

/-- A chosen real representative of a fixed projective point. -/
def realProjectivePointRep (q : realProjectivePoints I) : R := (realProjectivePoint_exists_rep q).choose

theorem realProjectivePointRep_ne_zero (q : realProjectivePoints I) : realProjectivePointRep q ≠ 0 :=
  (realProjectivePoint_exists_rep q).choose_spec.choose

@[simp] theorem realProjectivePointRep_mk (q : realProjectivePoints I) :
    realProjectivePoint (realProjectivePointRep q) (realProjectivePointRep_ne_zero q) = q :=
  (realProjectivePoint_exists_rep q).choose_spec.choose_spec

end

end Uniruledness.AbelianCover

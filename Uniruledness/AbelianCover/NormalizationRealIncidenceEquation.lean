import Uniruledness.AbelianCover.ToricRealBranchProjectiveMap
import Uniruledness.AbelianCover.RealProjectiveCubicMap
import Uniruledness.AbelianCover.NormalizationComplexConjugation

/-!
# Real projective incidence equations for the normalization
-/

namespace Uniruledness.AbelianCover

open Set Topology AlgebraicGeometry Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev R := toricRealPoints
private abbrev Z := normalizationComplexPoints
private abbrev F := normalizationRealPoints
private abbrev P := realProjectivePoints (Fin 4)
private abbrev U := Fin 3 → ℝ
private abbrev B := Fin 4 → ℝ
private abbrev T := Set.Icc (0 : ℝ) 1

local instance : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)

private theorem realToricVertex_exists (q : R) : ∃ i z, toricRealVertexMap i z = q := by
  obtain ⟨i, z, hz⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
  change toricComplexVertexMap i z = q.val at hz
  have h : toricComplexVertexMap i z ∈ toricRealPoints := hz.symm ▸ q.property
  let w := realToricCoordinateProjection z
  have hw : realToricCoordinateInclusion w = z := funext ((toricComplexVertexMap_mem_realPoints_iff i z).mp h)
  exact ⟨i, w, Subtype.ext ((congrArg (toricComplexVertexMap i) hw).trans hz)⟩

private theorem complexVec_ne_zero (x : B) (hx : x ≠ 0) : (fun b => (x b : ℂ)) ≠ 0 := by
  intro h
  apply hx
  funext b
  exact Complex.ofReal_injective (congrFun h b)

private theorem realPoint_rep_coe (x : B) (hx : x ≠ 0) :
    (realProjectivePoint x hx).val = Projectivization.mk ℂ (fun b => (x b : ℂ)) (complexVec_ne_zero x hx) := rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At parameter zero the real incidence equation is exactly the actual
projective normalization equation, also at the branch locus. -/
theorem normalizationRealIncidence_zero_iff (y : R) (r : P) :
    (y.val.val, r.val) ∈ normalizationComplexPoints ↔
      realProjectiveCubicMap ⟨0, by simp⟩ r = toricRealBranchProjectiveMap y := by
  obtain ⟨i, z, rfl⟩ := realToricVertex_exists y
  let w := realToricCoordinateInclusion z
  let x := realProjectivePointRep r
  have hx : x ≠ 0 := realProjectivePointRep_ne_zero r
  let v : Fin 4 → ℂ := fun b => (x b : ℂ)
  have hv : v ≠ 0 := complexVec_ne_zero x hx
  let s := realToricBranchVector i z
  have hs : s ≠ 0 := realToricBranchVector_ne_zero i z
  have hR : r.val = Projectivization.mk ℂ v hv := (congrArg Subtype.val (realProjectivePointRep_mk r)).symm.trans (realPoint_rep_coe x hx)
  have hX : (fun b => x b ^ 3) ≠ 0 := by
    intro h
    apply hx
    funext b
    by_contra hNZ
    exact pow_ne_zero 3 hNZ (congrFun h b)
  have hCubic : realProjectiveCubicMap ⟨0, by simp⟩ r = realProjectivePoint (fun b => x b ^ 3) hX := by
    have h := realProjectiveCubicMap_zero_rep x hx
    rw [realProjectivePointRep_mk] at h
    exact h
  rw [toricRealBranchProjectiveMap_vertexMap, hCubic]
  constructor
  · intro h
    let q : Z := ⟨((toricComplexVertexMap i w).val, r.val), h⟩
    obtain ⟨c, hc, hCube⟩ := normalizationComplexRadicalRep_cube i w q rfl
    have hQ : q.val.2 = Projectivization.mk ℂ v hv := hR
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
      ((Projectivization.mk_rep q.val.2).trans hQ)
    have haNZ : a ≠ 0 := by
      intro hZero
      apply q.val.2.rep_ne_zero
      rw [← ha, hZero, zero_smul]
    apply (realProjectivePoint_eq_iff _ _ _ _).mpr
    refine ⟨(c / a ^ 3).re, funext fun b => ?_⟩
    have h := hCube b
    have haB : a * (x b : ℂ) = q.val.2.rep b := congrFun ha b
    change q.val.2.rep b ^ 3 = c * MvPolynomial.aeval (realToricCoordinateInclusion z) (hBranchPolynomialSection ℂ i b) at h
    have hBranch : (s b : ℂ) = MvPolynomial.aeval (realToricCoordinateInclusion z) (hBranchPolynomialSection ℂ i b) := realToricBranchVector_complexify i z b
    rw [← haB, mul_pow, ← hBranch] at h
    have h' : (x b : ℂ) ^ 3 = (c / a ^ 3) * (s b : ℂ) := by
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (pow_ne_zero _ haNZ)).mpr
      rw [mul_comm]
      exact h
    have hRe := congrArg Complex.re h'
    simpa [s, ← Complex.ofReal_pow, Complex.mul_re, smul_eq_mul] using hRe.symm
  · intro h
    obtain ⟨a, ha⟩ := (realProjectivePoint_eq_iff _ _ _ _).mp h
    have hANZ : a ≠ 0 := by
      intro hZero
      apply hX
      rw [← ha, hZero, zero_smul]
    change ((toricComplexVertexMap i w).val, r.val) ∈ normalizationComplexPoints
    rw [hR]
    apply normalizationProjectiveRadicalPoint_mem i w v hv (a : ℂ) (Complex.ofReal_ne_zero.mpr hANZ)
    intro b
    have hB : a * s b = x b ^ 3 := congrFun ha b
    change (x b : ℂ) ^ 3 = (a : ℂ) * MvPolynomial.aeval (realToricCoordinateInclusion z) (hBranchPolynomialSection ℂ i b)
    have hBranch : (s b : ℂ) = MvPolynomial.aeval (realToricCoordinateInclusion z) (hBranchPolynomialSection ℂ i b) := realToricBranchVector_complexify i z b
    rw [← hBranch, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hB]


end

end Uniruledness.AbelianCover

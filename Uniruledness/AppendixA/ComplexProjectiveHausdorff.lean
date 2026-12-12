import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Ring

/-!
# The Hausdorff property of complex projective space
-/

namespace Uniruledness.AppendixA

open Set Topology
open scoped LinearAlgebra.Projectivization

variable {I : Type*} [Fintype I]

private theorem complexProjective_mk_eq_iff_minors
    (u v : {w : I → ℂ // w ≠ 0}) :
    Projectivization.mk' ℂ u = Projectivization.mk' ℂ v ↔
      ∀ i j, u.val i * v.val j = u.val j * v.val i := by
  rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩ i j
    rw [← ha]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    have hv : ∃ j, v.val j ≠ 0 := by
      by_contra! hz
      exact v.property (funext hz)
    obtain ⟨j, hj⟩ := hv
    refine ⟨u.val j / v.val j, ?_⟩
    funext i
    change u.val j / v.val j * v.val i = u.val i
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    exact (h i j).symm

/-- The ordinary complex projectivization is Hausdorff because the
equivalence relation of collinear nonzero vectors is closed. -/
theorem complexProjectivization_t2Space (I : Type*) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) := by
  apply (t2Space_iff_of_isOpenQuotientMap (Projectivization.isOpenQuotientMap_mk' (K := ℂ)
    (V := I → ℂ))).mpr
  let W := {w : I → ℂ // w ≠ 0}
  have hEq : {q : W × W | Projectivization.mk' ℂ q.1 = Projectivization.mk' ℂ q.2} =
      ⋂ i : I, ⋂ j : I, {q : W × W | q.1.val i * q.2.val j = q.1.val j * q.2.val i} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter]
    exact complexProjective_mk_eq_iff_minors q.1 q.2
  rw [hEq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
  · exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  · exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

end Uniruledness.AppendixA

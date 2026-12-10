import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Uniruledness.AbelianCover.CubicRootDeckDifferentials
import Uniruledness.AbelianCover.CubicRootMonomialBasis

/-!
# Character eigenspaces for scaling the three cubic roots
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (a : Fin 3 → A) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)

/-- The deck generator which scales exactly the chosen cubic root. -/
def cubicRootCoordinateScale (i : Fin 3) : CubicRootAlgebra a →ₐ[A] CubicRootAlgebra a :=
  cubicRootScale a (fun j => if j = i then algebraMap K A ξ else 1) (fun j => by
    by_cases hj : j = i
    · rw [if_pos hj, ← map_pow, hξ.pow_eq_one, map_one]
    · rw [if_neg hj, one_pow])

set_option maxHeartbeats 3100000 in
set_option backward.isDefEq.respectTransparency false in
theorem cubicRootCoordinateScale_basis (i : Fin 3) (c : CoverCharacter) :
    cubicRootCoordinateScale a hξ i (cubicRootMonomialBasis a c) =
      algebraMap K A (ξ ^ (c i).val) • cubicRootMonomialBasis a c := by
  let P := CubicRootAlgebra a
  let t (j : Fin 3) : A := if j = i then algebraMap K A ξ else 1
  have hRoot (j : Fin 3) :
      cubicRootCoordinateScale a hξ i (cubicRoot a j) = algebraMap A P (t j) * cubicRoot a j :=
    cubicRootScale_root _ _ _ _
  have hWeight : (∏ j : Fin 3, t j ^ (c j).val) = algebraMap K A (ξ ^ (c i).val) := by
    rw [Finset.prod_eq_single i]
    · simp [t]
    · intro j _ hj
      simp [t, hj]
    · simp
  have hMapped : (∏ j : Fin 3, algebraMap A P (t j) ^ (c j).val) =
      algebraMap A P (algebraMap K A (ξ ^ (c i).val)) := by
    simp_rw [← map_pow (algebraMap A P)]
    rw [← map_prod, hWeight]
  rw [cubicRootMonomialBasis_apply, map_prod]
  simp only [map_pow, hRoot, mul_pow]
  rw [Finset.prod_mul_distrib, hMapped, map_pow (algebraMap K A)] <;>
    exact (Algebra.smul_def ((algebraMap K A) ξ ^ (c i).val) _).symm

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem cubicRootCoordinateScale_repr (i : Fin 3) (c : CoverCharacter) (x : CubicRootAlgebra a) :
    (cubicRootMonomialBasis a).repr (cubicRootCoordinateScale a hξ i x) c =
      algebraMap K A (ξ ^ (c i).val) * (cubicRootMonomialBasis a).repr x c := by
  let b := cubicRootMonomialBasis a
  let D := cubicRootCoordinateScale a hξ i
  let r := algebraMap K A (ξ ^ (c i).val)
  have h : (b.coord c).comp D.toLinearMap = r • b.coord c := by
    apply b.ext
    intro z
    change b.repr (D (b z)) c = r * b.repr (b z) c
    rw [cubicRootCoordinateScale_basis, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    by_cases hcz : z = c
    · subst z
      rfl
    · simp [Finsupp.single_apply, hcz, Ne.symm hcz]
  exact DFunLike.congr_fun h x

variable [IsDomain A]

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The three simultaneous scaling eigenconditions single out exactly the
rank-one span of the corresponding root monomial. -/
theorem cubicRootCoordinateScale_eigenspace (c : CoverCharacter) (x : CubicRootAlgebra a) :
    (∀ i, cubicRootCoordinateScale a hξ i x = algebraMap K A (ξ ^ (c i).val) • x) ↔
      ∃ r : A, x = r • cubicRootMonomialBasis a c := by
  let b := cubicRootMonomialBasis a
  constructor
  · intro hx
    refine ⟨b.repr x c, b.ext_elem (fun z => ?_)⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    by_cases hzc : z = c
    · subst z
      simp
    · have hSep : ∃ i, z i ≠ c i := by
        by_contra! hn
        exact hzc (funext hn)
      obtain ⟨i, hi⟩ := hSep
      have hWeight : algebraMap K A (ξ ^ (z i).val) ≠ algebraMap K A (ξ ^ (c i).val) := by
        intro h
        apply hi
        apply ZMod.val_injective
        exact hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((algebraMap K A).injective h)
      have hCoeff := congrArg (fun v => b.repr v z) (hx i)
      rw [cubicRootCoordinateScale_repr, map_smul, Finsupp.smul_apply, smul_eq_mul] at hCoeff
      have hZero : b.repr x z = 0 := by
        by_contra hn
        exact hWeight (mul_right_cancel₀ hn hCoeff)
      simp [Finsupp.single_apply, hzc, Ne.symm hzc, hZero]
  · rintro ⟨r, rfl⟩ i
    rw [map_smul, cubicRootCoordinateScale_basis, smul_comm]

end

end Uniruledness.AbelianCover

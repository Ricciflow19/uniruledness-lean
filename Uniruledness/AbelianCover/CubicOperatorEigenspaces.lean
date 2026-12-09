import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eigenspace decomposition for an order-three linear operator
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The projector onto the weight `l` of an order-three operator. -/
def cubicEigenprojector (T : V →ₗ[K] V) (l : K) : V →ₗ[K] V :=
  (3 : K)⁻¹ • (LinearMap.id + l ^ 2 • T + l • T.comp T)

theorem cubicEigenprojector_apply (T : V →ₗ[K] V) (l : K) (x : V) :
    cubicEigenprojector T l x = (3 : K)⁻¹ • (x + l ^ 2 • T x + l • T (T x)) :=
  rfl

private theorem cubeScalar_mul_sq {l : K} (h : l ^ 3 = 1) : l * l ^ 2 = 1 := by
  rw [← pow_succ', h]

private theorem three_smul_vector (x : V) : x + x + x = (3 : K) • x := by
  rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem cubicEigenprojector_eigen (T : V →ₗ[K] V) (hT : ∀ x, T (T (T x)) = x)
    {l : K} (hl : l ^ 3 = 1) (x : V) :
    T (cubicEigenprojector T l x) = l • cubicEigenprojector T l x := by
  rw [cubicEigenprojector_apply, map_smul, map_add, map_add, map_smul, map_smul, hT, smul_comm l (3 : K)⁻¹]
  congr 1
  simp only [smul_add, smul_smul, cubeScalar_mul_sq hl, one_smul, ← pow_two]
  abel

theorem cubicEigenprojector_on_eigen (T : V →ₗ[K] V) {l : K} (hl : l ^ 3 = 1) (x : V) (hx : T x = l • x) :
    cubicEigenprojector T l x = x := by
  have h₂ : T (T x) = l ^ 2 • x := by
    rw [hx, map_smul, hx, smul_smul, pow_two]
  rw [cubicEigenprojector_apply, h₂, hx, smul_smul, smul_smul, cubeScalar_mul_sq hl,
    mul_comm (l ^ 2) l, cubeScalar_mul_sq hl, one_smul, three_smul_vector (K := K), smul_smul,
    inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0), one_smul]

theorem cubicEigenprojector_off_eigen (T : V →ₗ[K] V) (hT : ∀ x, T (T (T x)) = x)
    {l m : K} (hl : l ^ 3 = 1) (hne : l ≠ m) (x : V) (hx : T x = m • x) :
    cubicEigenprojector T l x = 0 := by
  have hComm : T (cubicEigenprojector T l x) = cubicEigenprojector T l (T x) := by
    simp only [cubicEigenprojector_apply, map_smul, map_add]
  rw [cubicEigenprojector_eigen T hT hl, hx, map_smul] at hComm
  have hz : (l - m) • cubicEigenprojector T l x = 0 := by
    rw [sub_smul, hComm, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem primitiveCubeUnity_sum {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    1 + ξ + ξ ^ 2 = 0 := by
  have hn : ξ ≠ 1 := by
    intro h
    have hc : (1 : ℕ) = 0 :=
      hξ.pow_inj (by decide) (by decide) (by simp [h] : ξ ^ (1 : ℕ) = ξ ^ (0 : ℕ))
    exact one_ne_zero hc
  have h : (ξ - 1) * (1 + ξ + ξ ^ 2) = 0 := by
    calc
      _ = ξ ^ 3 - 1 := by ring
      _ = 0 := by rw [hξ.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)

private theorem primitiveCubeUnity_four {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    (ξ ^ 2) ^ 2 = ξ := by
  rw [← pow_mul, show (2 : ℕ) * 2 = 3 + 1 by decide, pow_add, hξ.pow_eq_one, one_mul, pow_one]

private theorem primitiveCubePower_cube {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (i : Fin 3) :
    (ξ ^ (i : ℕ)) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one, one_pow]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem sum_cubicEigenprojector (T : V →ₗ[K] V) {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (x : V) :
    (∑ i : Fin 3, cubicEigenprojector T (ξ ^ (i : ℕ)) x) = x := by
  have h₁ : (∑ i : Fin 3, ξ ^ (i : ℕ)) = 0 := by
    rw [Fin.sum_univ_three]
    simpa using primitiveCubeUnity_sum hξ
  have h₂ : (∑ i : Fin 3, (ξ ^ (i : ℕ)) ^ 2) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 by decide, pow_zero, pow_one,
      one_pow, primitiveCubeUnity_four hξ]
    rw [add_right_comm, primitiveCubeUnity_sum hξ]
  have h₃ : (∑ _ : Fin 3, x) = (3 : K) • x := by
    rw [Fin.sum_univ_three, three_smul_vector (K := K)]
  simp only [cubicEigenprojector_apply, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul,
    h₁, h₂, h₃, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0), one_smul]

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A linear operator with cube equal to the identity splits its whole
module into the three eigenspaces, without any finite-dimensionality assumption. -/
def cubicLinearEigenspacesEquiv (T : V →ₗ[K] V) (hT : ∀ x, T (T (T x)) = x)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    V ≃ₗ[K] (∀ i : Fin 3, Module.End.eigenspace T (ξ ^ (i : ℕ))) := by
  let P (i : Fin 3) := cubicEigenprojector T (ξ ^ (i : ℕ))
  let T' (i : Fin 3) := Module.End.eigenspace T (ξ ^ (i : ℕ))
  refine
    { toFun := fun x i => ⟨P i x, Module.End.mem_eigenspace_iff.mpr
        (cubicEigenprojector_eigen T hT (primitiveCubePower_cube hξ i) x)⟩
      invFun := fun x => ∑ i, (x i).val
      map_add' := fun x y => funext fun i => Subtype.ext ((P i).map_add x y)
      map_smul' := fun t x => funext fun i => Subtype.ext ((P i).map_smul t x)
      left_inv := sum_cubicEigenprojector T hξ
      right_inv := ?_ }
  intro x
  funext i
  apply Subtype.ext
  change P i (∑ j : Fin 3, (x j).val) = (x i).val
  rw [map_sum, Finset.sum_eq_single i]
  · exact cubicEigenprojector_on_eigen T (primitiveCubePower_cube hξ i) (x i).val
      (Module.End.mem_eigenspace_iff.mp (x i).property)
  · intro j _ hji
    exact cubicEigenprojector_off_eigen T hT (primitiveCubePower_cube hξ i)
      (fun h => hji (Fin.ext (hξ.pow_inj i.isLt j.isLt h).symm)) (x j).val
      (Module.End.mem_eigenspace_iff.mp (x j).property)
  · simp

end

end Uniruledness.AbelianCover

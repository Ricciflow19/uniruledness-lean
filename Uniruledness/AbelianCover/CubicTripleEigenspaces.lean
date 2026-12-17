import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Uniruledness.AbelianCover.CubicOperatorEigenspaces

/-!
# Simultaneous decomposition of three commuting cubic operators
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K V W : Type*} [Field K] [CharZero K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem cubicEigenprojector_natural (T : V →ₗ[K] V) (S : W →ₗ[K] W)
    (f : V →ₗ[K] W) (h : ∀ x, f (T x) = S (f x)) (l : K) (x : V) :
    f (cubicEigenprojector T l x) = cubicEigenprojector S l (f x) := by
  simp only [cubicEigenprojector_apply, map_smul, map_add, h]

private def finThreeFunctionEquiv : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 where
  toFun c := (c 0, c 1, c 2)
  invFun c := ![c.1, c.2.1, c.2.2]
  left_inv c := funext fun i => by fin_cases i <;> rfl
  right_inv c := rfl

private theorem cubeWeight_cube {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : Fin 3) :
    (ξ ^ (a : ℕ)) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hξ.pow_eq_one, one_pow]

/-- The simultaneous eigenspace specified by one cubic exponent in each direction. -/
def cubicTripleEigenspace (T : Fin 3 → V →ₗ[K] V) (ξ : K) (a : Fin 3 → Fin 3) : Submodule K V :=
  ⨅ i, Module.End.eigenspace (T i) (ξ ^ (a i : ℕ))

private def cubicTripleProjector (T : Fin 3 → V →ₗ[K] V) (ξ : K) (a : Fin 3 → Fin 3) :
    V →ₗ[K] V :=
  (cubicEigenprojector (T 0) (ξ ^ (a 0 : ℕ))).comp
    ((cubicEigenprojector (T 1) (ξ ^ (a 1 : ℕ))).comp (cubicEigenprojector (T 2) (ξ ^ (a 2 : ℕ))))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cubicTripleProjector_sum (T : Fin 3 → V →ₗ[K] V)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (x : V) :
    (∑ a : Fin 3 → Fin 3, cubicTripleProjector T ξ a x) = x := by
  let Q (q : Fin 3 × Fin 3 × Fin 3) :=
    cubicEigenprojector (T 0) (ξ ^ (q.1 : ℕ))
      (cubicEigenprojector (T 1) (ξ ^ (q.2.1 : ℕ))
        (cubicEigenprojector (T 2) (ξ ^ (q.2.2 : ℕ)) x))
  calc
    _ = ∑ q : Fin 3 × Fin 3 × Fin 3, Q q := Fintype.sum_equiv finThreeFunctionEquiv _ _ (fun _ => rfl)
    _ = x := by
      rw [Fintype.sum_prod_type]
      simp only [Q, Fintype.sum_prod_type]
      simp_rw [← map_sum, sum_cubicEigenprojector _ hξ]

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Three commuting cubic operators decompose the whole module into
the 27 simultaneous eigenspaces. -/
def cubicTripleEigenspacesEquiv (T : Fin 3 → V →ₗ[K] V) (hT : ∀ i x, T i (T i (T i x)) = x)
    (hComm : ∀ i j x, T i (T j x) = T j (T i x)) {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    V ≃ₗ[K] (∀ a : Fin 3 → Fin 3, cubicTripleEigenspace T ξ a) := by
  let P (j a : Fin 3) := cubicEigenprojector (T j) (ξ ^ (a : ℕ))
  let Q := cubicTripleProjector T ξ
  have hMove (i j a : Fin 3) (x : V) : T i (P j a x) = P j a (T i x) :=
    cubicEigenprojector_natural (T j) (T j) (T i) (hComm i j) _ x
  have hEigen (i a : Fin 3) (x : V) : T i (P i a x) = (ξ ^ (a : ℕ)) • P i a x :=
    cubicEigenprojector_eigen (T i) (hT i) (cubeWeight_cube hξ a) x
  have hMem (a : Fin 3 → Fin 3) (x : V) : Q a x ∈ cubicTripleEigenspace T ξ a := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    apply Module.End.mem_eigenspace_iff.mpr
    change T i (P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x))) =
      ξ ^ (a i : ℕ) • P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x))
    fin_cases i
    · exact hEigen 0 _ _
    · change T 1 (P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x))) =
        ξ ^ (a 1 : ℕ) • P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x))
      rw [hMove 1 0, hEigen 1, map_smul]
    · change T 2 (P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x))) =
        ξ ^ (a 2 : ℕ) • P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x))
      rw [hMove 2 0, hMove 2 1, hEigen 2, map_smul, map_smul]
  have hDiag (a b : Fin 3 → Fin 3) (x : cubicTripleEigenspace T ξ b) :
      Q a x.val = if a = b then x.val else 0 := by
    have hx (i : Fin 3) : T i x.val = ξ ^ (b i : ℕ) • x.val :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp x.property i)
    have hp (i : Fin 3) : P i (a i) x.val = if a i = b i then x.val else 0 := by
      by_cases h : a i = b i
      · rw [if_pos h, h]
        exact cubicEigenprojector_on_eigen (T i) (cubeWeight_cube hξ (b i)) x.val (hx i)
      · rw [if_neg h]
        exact cubicEigenprojector_off_eigen (T i) (hT i) (cubeWeight_cube hξ (a i))
          (fun he => h (Fin.ext (hξ.pow_inj (a i).isLt (b i).isLt he))) x.val (hx i)
    change P 0 (a 0) (P 1 (a 1) (P 2 (a 2) x.val)) = _
    by_cases h : a = b
    · subst b
      have hAt (i : Fin 3) : P i (a i) x.val = x.val := by simpa using hp i
      rw [hAt 2, hAt 1, hAt 0, if_pos rfl]
    · by_cases h₂ : a 2 = b 2
      · rw [hp 2, if_pos h₂]
        by_cases h₁ : a 1 = b 1
        · rw [hp 1, if_pos h₁, hp 0, if_neg h]
          have h₀ : a 0 ≠ b 0 := fun h₀ => h (funext fun i => by fin_cases i <;> assumption)
          rw [if_neg h₀]
        · rw [hp 1, if_neg h₁, map_zero, if_neg h]
      · rw [hp 2, if_neg h₂, map_zero, map_zero, if_neg h]
  refine
    { toFun := fun x a => ⟨Q a x, hMem a x⟩
      invFun := fun x => ∑ a, (x a).val
      left_inv := cubicTripleProjector_sum T hξ
      right_inv := ?_
      map_add' := fun x y => funext fun a => Subtype.ext ((Q a).map_add x y)
      map_smul' := fun r x => funext fun a => Subtype.ext ((Q a).map_smul r x) }
  intro x
  funext a
  apply Subtype.ext
  change Q a (∑ b, (x b).val) = (x a).val
  rw [map_sum, Finset.sum_eq_single a]
  · simp [hDiag]
  · intro b _ hba
    simp [hDiag, Ne.symm hba]
  · simp

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.BranchData
import Uniruledness.AbelianCover.CubicTripleEigenspaces

/-!
# Character decomposition of a three-generator cubic action
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private def deckCoordinate (i : Fin 3) : CoverCharacter := Pi.single i 1

/-- Scalar by which a deck element acts on the given character. -/
def cubicDeckWeight (ξ : K) (a g : CoverCharacter) : K :=
  ξ ^ (∑ i : Fin 3, a i * g i).val

private theorem cubicDeckWeight_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a g h : CoverCharacter) :
    cubicDeckWeight ξ a (g + h) = cubicDeckWeight ξ a g * cubicDeckWeight ξ a h := by
  simp only [cubicDeckWeight, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hξ.pow_eq_one

private theorem cubicDeckWeight_coordinate (ξ : K) (a : CoverCharacter) (i : Fin 3) :
    cubicDeckWeight ξ a (deckCoordinate i) = ξ ^ (a i).val := by
  unfold cubicDeckWeight deckCoordinate
  congr 2
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem deckCoordinates_sum (g : CoverCharacter) :
    (∑ i : Fin 3, (g i).val • deckCoordinate i) = g := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [deckCoordinate, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
  · intro i _ hi
    simp [deckCoordinate, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

private theorem deckCoordinate_three (i : Fin 3) : (3 : ℕ) • deckCoordinate i = 0 := by
  funext j
  change (3 : ℕ) • deckCoordinate i j = 0
  rw [nsmul_eq_mul]
  have hz : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [hz, zero_mul]

variable (D : CoverCharacter → V →ₗ[K] V)
variable (hZero : ∀ x, D 0 x = x) (hAdd : ∀ g h x, D (g + h) x = D g (D h x))

include hZero hAdd in
set_option backward.isDefEq.respectTransparency false in
/-- It suffices to check the weight equation on the three coordinate
generators of the deck group. -/
theorem cubicDeckEigen_iff_coordinates {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (x : V) :
    (∀ g, D g x = cubicDeckWeight ξ a g • x) ↔
      ∀ i, D (deckCoordinate i) x = ξ ^ (a i).val • x := by
  constructor
  · intro hx i
    simpa only [cubicDeckWeight_coordinate] using hx (deckCoordinate i)
  · intro hx g
    have hAtZero : D 0 x = cubicDeckWeight ξ a 0 • x := by
      simpa [cubicDeckWeight] using hZero x
    have hCombine (g h : CoverCharacter) (hg : D g x = cubicDeckWeight ξ a g • x)
        (hh : D h x = cubicDeckWeight ξ a h • x) :
        D (g + h) x = cubicDeckWeight ξ a (g + h) • x := by
      rw [hAdd, hh, map_smul, hg, smul_smul, mul_comm, cubicDeckWeight_add hξ]
    have hMultiple (i : Fin 3) (n : ℕ) : D (n • deckCoordinate i) x =
        cubicDeckWeight ξ a (n • deckCoordinate i) • x := by
      induction n with
      | zero => simpa only [zero_nsmul] using hAtZero
      | succ n hn =>
        rw [succ_nsmul]
        apply hCombine <;> first | exact hn | simpa only [cubicDeckWeight_coordinate] using hx i
    rw [← deckCoordinates_sum g]
    generalize (Finset.univ : Finset (Fin 3)) = S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hAtZero
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact hCombine _ _ (hMultiple i (g i).val) ih

/-- Common character space of the group action. -/
def cubicDeckEigenspace (ξ : K) (a : CoverCharacter) : Submodule K V where
  carrier := {x | ∀ g, D g x = cubicDeckWeight ξ a g • x}
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by
    change D g (_ + _) = _
    rw [map_add, hx g, hy g, smul_add]
  smul_mem' r {x} hx g := by
    change D g (r • _) = _
    rw [map_smul, hx g, smul_comm]

private def cubicCharacterFinEquiv : CoverCharacter ≃ (Fin 3 → Fin 3) where
  toFun a i := ⟨(a i).val, ZMod.val_lt _⟩
  invFun a i := ((a i).val : ZMod 3)
  left_inv a := funext fun i => ZMod.natCast_zmod_val (a i)
  right_inv a := funext fun i => Fin.ext (ZMod.val_natCast_of_lt (a i).isLt)

include hZero hAdd in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The 27 simultaneous eigenspaces give a linear product
decomposition of any cubic deck representation. -/
def cubicDeckEigenspacesEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    V ≃ₗ[K] (∀ a : CoverCharacter, cubicDeckEigenspace D ξ a) := by
  let T (i : Fin 3) := D (deckCoordinate i)
  have hT (i : Fin 3) (x : V) : T i (T i (T i x)) = x := by
    change D (deckCoordinate i) (D (deckCoordinate i) (D (deckCoordinate i) x)) = x
    rw [← hAdd, ← hAdd, ← two_nsmul, ← succ_nsmul, deckCoordinate_three, hZero]
  have hComm (i j : Fin 3) (x : V) : T i (T j x) = T j (T i x) := by
    change D (deckCoordinate i) (D (deckCoordinate j) x) = D (deckCoordinate j) (D (deckCoordinate i) x)
    rw [← hAdd, ← hAdd, add_comm]
  have hSub (a : CoverCharacter) :
      cubicTripleEigenspace T ξ (cubicCharacterFinEquiv a) = cubicDeckEigenspace D ξ a := by
    ext x
    exact (by
      rw [cubicTripleEigenspace, Submodule.mem_iInf]
      simp only [Module.End.mem_eigenspace_iff]
      change (∀ i, D (deckCoordinate i) x = ξ ^ (a i).val • x) ↔
        ∀ g, D g x = cubicDeckWeight ξ a g • x
      exact (cubicDeckEigen_iff_coordinates D hZero hAdd hξ a x).symm)
  let e := cubicTripleEigenspacesEquiv T hT hComm hξ
  exact e.trans
    ((LinearEquiv.piCongrLeft K (fun b => cubicTripleEigenspace T ξ b) cubicCharacterFinEquiv).symm.trans
      (LinearEquiv.piCongrRight fun a => LinearEquiv.ofEq _ _ (hSub a)))

include hZero hAdd in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Summing the inclusions of the 27 character spaces recovers the
original representation, with a unique tuple of summands. -/
theorem cubicDeckEigenspaces_assembly_bijective {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Function.Bijective (fun v : ∀ a : CoverCharacter, cubicDeckEigenspace D ξ a =>
      ∑ a, (v a).val) := by
  let E := cubicDeckEigenspacesEquiv D hZero hAdd hξ
  have hApply (v : ∀ a : CoverCharacter, cubicDeckEigenspace D ξ a) : E.symm v = ∑ a, (v a).val := by
    have tripleApply (T : Fin 3 → V →ₗ[K] V) (hT : ∀ i x, T i (T i (T i x)) = x)
        (hComm : ∀ i j x, T i (T j x) = T j (T i x))
        (w : ∀ b : Fin 3 → Fin 3, cubicTripleEigenspace T ξ b) :
        (cubicTripleEigenspacesEquiv T hT hComm hξ).symm w = ∑ b, (w b).val := rfl
    change (cubicDeckEigenspacesEquiv D hZero hAdd hξ).symm v = _
    unfold cubicDeckEigenspacesEquiv
    simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm, tripleApply]
    apply Fintype.sum_equiv cubicCharacterFinEquiv.symm
    intro b
    obtain ⟨a, rfl⟩ := cubicCharacterFinEquiv.surjective b
    let T (i : Fin 3) := D (deckCoordinate i)
    let P (b : Fin 3 → Fin 3) := cubicTripleEigenspace T ξ b
    have hEval (x : ∀ a, P (cubicCharacterFinEquiv a)) :
        (LinearEquiv.piCongrLeft K (fun b => ↥(P b)) cubicCharacterFinEquiv) x
          (cubicCharacterFinEquiv a) = x a := by
      change Equiv.piCongrLeft (fun b => ↥(P b)) cubicCharacterFinEquiv x
        (cubicCharacterFinEquiv a) = x a
      exact Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [hEval, LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
      LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, Equiv.symm_apply_apply]
  rw [show (fun v : ∀ a, cubicDeckEigenspace D ξ a => ∑ a, (v a).val) = E.symm from
    funext (fun v => (hApply v).symm)]
  exact E.symm.bijective

end

end Uniruledness.AbelianCover

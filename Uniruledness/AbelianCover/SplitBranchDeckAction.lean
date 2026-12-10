import Uniruledness.AbelianCover.BranchAlgebraCharacterAction
import Uniruledness.AbelianCover.SplitBranchAlgebra

/-!
# The deck action permutes the split branch components
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

universe u

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A deck element scales the local cubic radical by the
corresponding power of the primitive cube root. -/
theorem branchAlgebraCharacterAction_radical (s : Fin 4 → A) (u : Aˣ)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) (i : Fin 3) :
    branchAlgebraCharacterAction s hξ g (branchRadical s u i) =
      algebraMap K A (ξ ^ (g i).val) • branchRadical s u i := by
  have hSum : (∑ j : Fin 3, branchCoordinateCharacter i j * g j) = g i := by
    rw [Finset.sum_eq_single i]
    · simp [branchCoordinateCharacter]
    · intro j _ h
      simp [branchCoordinateCharacter, Pi.single_eq_of_ne h]
    · simp
  rw [branchRadical, branchAlgebraCharacterAction_basis, hSum, Algebra.smul_def]
  change branchBasis s (branchCoordinateCharacter i) (algebraMap K A (ξ ^ (g i).val) * ↑u⁻¹) =
    branchBasis s 0 (algebraMap K A (ξ ^ (g i).val)) * branchBasis s (branchCoordinateCharacter i) ↑u⁻¹
  rw [branchBasis_mul, zero_add, branchFactor_zero_left, mul_one]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating after a deck action is evaluation at the shifted
choice of roots. -/
theorem evaluateBranchRadicals_comp_characterAction (s : Fin 4 → A) (u : Aˣ)
    (hu : s 3 = (u : A)) {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter)
    (t t' : Fin 3 → A)
    (ht : ∀ i, t i ^ 3 * algebraMap A A (s 3) = algebraMap A A (s i.castSucc))
    (ht' : ∀ i, t' i ^ 3 * algebraMap A A (s 3) = algebraMap A A (s i.castSucc))
    (hShift : ∀ i, t' i = algebraMap K A (ξ ^ (g i).val) * t i) :
    (evaluateBranchRadicals s t ht).comp (branchAlgebraCharacterAction s hξ g) =
      evaluateBranchRadicals s t' ht' := by
  let F := (evaluateBranchRadicals s t ht).comp (branchAlgebraCharacterAction s hξ g)
  let G := evaluateBranchRadicals s t' ht'
  apply AlgHom.ext
  intro x
  have hx : x ∈ Algebra.adjoin A (Set.range (branchRadical s u)) := by
    rw [branchRadicals_adjoin_eq_top s u hu]
    exact Subalgebra.mem_top
  refine Algebra.adjoin_induction (p := fun x _ => F x = G x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    change evaluateBranchRadicals s t ht (branchAlgebraCharacterAction s hξ g (branchRadical s u i)) =
      evaluateBranchRadicals s t' ht' (branchRadical s u i)
    rw [branchAlgebraCharacterAction_radical, map_smul,
      evaluateBranchRadicals_radical s u hu, evaluateBranchRadicals_radical s u hu,
      smul_eq_mul, hShift]
  · intro a
    exact (F.commutes a).trans (G.commutes a).symm
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro x y _ _ hx hy
    simp only [map_mul, hx, hy]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the split model with roots indexed by the primitive cube root,
the deck action acts on the product coordinates by translation. -/
theorem splitBranchAlgebraEquiv_characterAction [IsNoetherianRing A] (s : Fin 4 → A) (u : Aˣ)
    (hu : s 3 = (u : A)) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (root : Fin 3 → ZMod 3 → A)
    (hRoot : ∀ i j, root i j ^ 3 * s 3 = s i.castSucc)
    (hUnit : ∀ i j j', j ≠ j' → IsUnit (root i j - root i j'))
    (hShift : ∀ i a b, root i (a + b) = algebraMap K A (ξ ^ b.val) * root i a)
    (g b : CoverCharacter) (x : BranchAlgebra s) :
    splitBranchAlgebraEquiv s u hu root hRoot hUnit (branchAlgebraCharacterAction s hξ g x) b =
      splitBranchAlgebraEquiv s u hu root hRoot hUnit x (b + g) := by
  let t := fun i => root i (b i)
  let t' := fun i => root i ((b + g) i)
  have ht (i : Fin 3) : t i ^ 3 * algebraMap A A (s 3) = algebraMap A A (s i.castSucc) := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hRoot i (b i)
  have ht' (i : Fin 3) : t' i ^ 3 * algebraMap A A (s 3) = algebraMap A A (s i.castSucc) := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hRoot i ((b + g) i)
  have hShift' (i : Fin 3) : t' i = algebraMap K A (ξ ^ (g i).val) * t i :=
    hShift i (b i) (g i)
  exact DFunLike.congr_fun (evaluateBranchRadicals_comp_characterAction s u hu hξ g t t' ht ht' hShift') x

end

end Uniruledness.AbelianCover

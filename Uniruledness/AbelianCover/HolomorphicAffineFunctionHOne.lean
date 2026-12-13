import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Uniruledness.AbelianCover.HolomorphicCechOneOnAffineSpace
import Uniruledness.AbelianCover.HolomorphicFunctionSheaf
import Uniruledness.AbelianCover.TopologicalModuleCechSectionLifting

/-!
# First derived cohomology of holomorphic functions on affine space
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev Point (n : ℕ) := (⊤ : Opens (V n))
private abbrev identityAtlas (n : ℕ) (_ : Unit) := OpenPartialHomeomorph.refl (V n)

/-- The analytic function sheaf on complex coordinate space. -/
abbrev affineHolomorphicFunctionSheaf (n : ℕ) :=
  holomorphicFunctionModuleSheaf (identityAtlas n)

private def extendSection {n : ℕ} (U : Opens (V n)) (f : holomorphicFunctions (identityAtlas n) U)
    (x : V n) : ℂ := by
  classical
  exact if hx : x ∈ U then f.val ⟨x, hx⟩ else 0

private theorem extendSection_apply {n : ℕ} (U : Opens (V n)) (f : holomorphicFunctions (identityAtlas n) U)
    {x : V n} (hx : x ∈ U) : extendSection U f x = f.val ⟨x, hx⟩ := by
  exact dite_eq_left hx

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic overlap cocycles of the function sheaf on complex
affine space admit holomorphic primitives on the same cover. -/
theorem affineHolomorphicFunctionSheaf_hasCechOnePrimitives (n : ℕ) :
    TopologicalModuleHasCechOnePrimitives (affineHolomorphicFunctionSheaf n) := by
  classical
  intro U hU b hb
  let B (i j : Point n) := extendSection (U i ⊓ U j) (b i j)
  have hB (i j : Point n) : DifferentiableOn ℂ (B i j) ((U i : Set (V n)) ∩ U j) :=
    (mem_holomorphicFunctions_identity_iff (U i ⊓ U j) (b i j).val (B i j)
      (fun x => extendSection_apply _ _ x.property)).mp (b i j).property
  have hCov (x : V n) : ∃ i, x ∈ U i :=
    Opens.mem_iSup.mp (show x ∈ iSup U from hU.symm ▸ Opens.mem_top x)
  have hC (i j k : Point n) (x : V n) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      B i k x = B i j x + B j k x := by
    have hx : x ∈ (U i ⊓ U j ⊓ U k : Opens (V n)) := ⟨⟨hi, hj⟩, hk⟩
    have h := congrArg (fun f : holomorphicFunctions (identityAtlas n) (U i ⊓ U j ⊓ U k) =>
      f.val ⟨x, hx⟩) (hb i j k)
    rw [show B i k x = (b i k).val ⟨x, ⟨hi, hk⟩⟩ from extendSection_apply (U i ⊓ U k) (b i k) ⟨hi, hk⟩,
      show B i j x = (b i j).val ⟨x, ⟨hi, hj⟩⟩ from extendSection_apply (U i ⊓ U j) (b i j) ⟨hi, hj⟩,
      show B j k x = (b j k).val ⟨x, ⟨hj, hk⟩⟩ from extendSection_apply (U j ⊓ U k) (b j k) ⟨hj, hk⟩]
    exact h
  obtain ⟨w, hw, hwEq⟩ := exists_holomorphicCechOnePrimitive_affineSpace
    (fun i => U i) (fun i => (U i).isOpen) hCov B hB hC
  let a (i : Point n) : holomorphicFunctions (identityAtlas n) (U i) :=
    ⟨fun x => w i x.val,
      (mem_holomorphicFunctions_identity_iff (U i) (fun x => w i x.val) (w i) (fun _ => rfl)).mpr (hw i)⟩
  refine ⟨a, fun i j => ?_⟩
  apply Subtype.ext
  funext x
  have hx : (x : V n) ∈ (U i ⊓ U j : Opens (V n)) := x.property
  have h := hwEq i j x.val hx.1 hx.2
  rw [show B i j x.val = (b i j).val x from extendSection_apply _ _ hx] at h
  exact h

local instance affineFunctionHasExt (n : ℕ) :
    HasExt.{0} (TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (V n))) :=
  hasExt_of_enoughInjectives _

/-- First derived cohomology of the holomorphic function sheaf vanishes
on complex affine space. -/
theorem affineHolomorphicFunctionHOne_subsingleton (n : ℕ) :
    Subsingleton (topologicalModuleHOne (affineHolomorphicFunctionSheaf n)) :=
  topologicalModuleHOne_subsingleton_of_cechOnePrimitives _ (affineHolomorphicFunctionSheaf_hasCechOnePrimitives n)

end

end Uniruledness.AbelianCover

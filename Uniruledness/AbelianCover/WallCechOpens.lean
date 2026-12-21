import Uniruledness.AppendixA.WallSectionDegrees
import Uniruledness.AppendixA.WallCurveProper

/-!
# The two affine opens of the geometric wall curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] (w : WallIndex)

local instance wallCechOpenAffineImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

local instance wallCechOpenLaurentImmersion : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI : IsOpenImmersion (wallLaurentLeft K) := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

/-- The two affine opens of the wall curve, in the chosen wall coordinates. -/
def wallAffineCechOpen (e : Fin 2) : (wallCurve K w).Opens :=
  (wallAffineChart K w e).opensRange

theorem wallAffineCechOpen_isAffine (e : Fin 2) : IsAffineOpen (wallAffineCechOpen K w e) :=
  isAffineOpen_opensRange (wallAffineChart K w e)

theorem wallAffineCechOpen_iSup : iSup (wallAffineCechOpen K w) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, y, rfl⟩ := wallAffineCharts_jointlySurjective K w x
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  change wallAffineChart K w i y ∈ Set.range (wallAffineChart K w i)
  exact ⟨y, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem wallLaurentCurveMap_opensRange_eq :
    (wallLaurentCurveMap K w).opensRange = (({0,1} : Finset (Fin 2)).inf (wallAffineCechOpen K w)) := by
  let a := wallAffineChart K w 0
  let b := wallAffineChart K w 1
  let e := wallLaurentPullbackIso K w
  have h : e.hom ≫ (pullback.fst a b ≫ a) = wallLaurentCurveMap K w := by
    rw [← Category.assoc]
    exact congrArg (· ≫ a) (wallLaurentPullbackIso_hom_fst K w)
  apply TopologicalSpace.Opens.ext
  change Set.range (wallLaurentCurveMap K w) = (((( {0,1} : Finset (Fin 2)).inf (wallAffineCechOpen K w)) : (wallCurve K w).Opens) : Set (wallCurve K w))
  calc
    _ = Set.range (e.hom ≫ (pullback.fst a b ≫ a)) :=
      congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ wallCurve K w => Set.range f) h.symm
    _ = Set.range (pullback.fst a b ≫ a) :=
      congrArg (fun U : (wallCurve K w).Opens => (U : Set (wallCurve K w)))
        (Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.fst a b ≫ a))
    _ = Set.range a ∩ Set.range b := IsOpenImmersion.range_pullback_to_base_of_left a b
    _ = _ := by
      rw [show (({0,1} : Finset (Fin 2)).inf (wallAffineCechOpen K w)) = wallAffineCechOpen K w 0 ⊓ wallAffineCechOpen K w 1 by simp] <;> rfl

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ReciprocalRationalAffineNeighborhood
import Uniruledness.AbelianCover.FiniteDominantAffineCharts
import Uniruledness.AppendixA.WallCurveProper

/-!
# Local morphisms to the geometric projective line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
  (g : X ⟶ Spec (CommRingCat.of K)) (w : WallIndex) (v : X.functionField)

/-- The map of coefficient rings at the actual generic point over the
ground field. -/
def genericPointGroundMap : K →+* X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ g)).hom

/-- The corresponding morphism from the generic point to the
geometric projective line. -/
def rationalWallGenericMap : Spec X.functionField ⟶ wallCurve K w :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (genericPointGroundMap K g) v)) ≫
    wallAffineChart K w 0

variable {v} {x : X} (N : ReciprocalRationalAffineNeighborhood X v x)

/-- A section representing the parameter or its inverse gives a map
from its affine neighborhood to the corresponding projective-line chart. -/
def rationalWallNeighborhoodMap : Spec Γ(X,N.U) ⟶ wallCurve K w :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    (Spec.preimage (N.affine.fromSpec ≫ g)).hom N.value)) ≫ wallAffineChart K w N.side

set_option backward.isDefEq.respectTransparency false in
theorem rationalWallNeighborhoodMap_over :
    rationalWallNeighborhoodMap K g w N ≫ wallStructureMap K w = N.affine.fromSpec ≫ g := by
  calc
    rationalWallNeighborhoodMap K g w N ≫ wallStructureMap K w =
        Spec.map (Spec.preimage (N.affine.fromSpec ≫ g)) := by
      unfold rationalWallNeighborhoodMap wallStructureMap
      rw [Category.assoc, wallAffineChart_comp_structureMap, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact Polynomial.eval₂RingHom_comp_C (Spec.preimage (N.affine.fromSpec ≫ g)).hom N.value
    _ = _ := Spec.map_preimage _

set_option backward.isDefEq.respectTransparency false in
/-- The local morphism restricts at the generic point to the chosen
rational map, independently of which reciprocal chart was used. -/
theorem rationalWallNeighborhoodMap_generic (hv : v ≠ 0) :
    letI : Nonempty N.U := ⟨⟨x,N.mem⟩⟩
    Spec.map (X.germToFunctionField N.U) ≫ rationalWallNeighborhoodMap K g w N =
      rationalWallGenericMap K g w v := by
  letI : Nonempty N.U := ⟨⟨x,N.mem⟩⟩
  let A := Γ(X,N.U)
  let b := N.value
  let ψ := (Spec.preimage (N.affine.fromSpec ≫ g)).hom
  let φ := genericPointGroundMap K g
  letI : Algebra K X.functionField := φ.toAlgebra
  have hη : genericPoint X ∈ N.U :=
    ((genericPoint_spec X).mem_open_set_iff N.U.isOpen).mpr (by simpa using ‹Nonempty N.U›)
  have hG : Spec.map (X.germToFunctionField N.U) ≫ N.affine.fromSpec =
      X.fromSpecStalk (genericPoint X) := N.affine.fromSpecStalk_eq_fromSpecStalk hη
  have hψ : (X.germToFunctionField N.U).hom.comp ψ = φ := by
    have hh : CommRingCat.ofHom ψ ≫ X.germToFunctionField N.U = CommRingCat.ofHom φ := by
      apply Spec.map_injective
      change Spec.map (Spec.preimage (N.affine.fromSpec ≫ g) ≫ X.germToFunctionField N.U) =
        Spec.map (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ g))
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, hG]
    exact congrArg CommRingCat.Hom.hom hh
  have hval := N.value_eq
  let eval := Polynomial.eval₂RingHom ψ b
  have hEval : (X.germToFunctionField N.U).hom.comp eval =
      Polynomial.eval₂RingHom φ (if N.side = 0 then v else v⁻¹) := by
    apply Polynomial.ringHom_ext
    · intro c
      change (X.germToFunctionField N.U) (eval (Polynomial.C c)) =
        Polynomial.eval₂RingHom φ _ (Polynomial.C c)
      change (X.germToFunctionField N.U) (Polynomial.eval₂ ψ b (Polynomial.C c)) =
        Polynomial.eval₂ φ _ (Polynomial.C c)
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
      exact DFunLike.congr_fun hψ c
    · change (X.germToFunctionField N.U) (eval Polynomial.X) = _
      change (X.germToFunctionField N.U) (Polynomial.eval₂ ψ b Polynomial.X) =
        Polynomial.eval₂ φ _ Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X]
      exact hval
  unfold rationalWallNeighborhoodMap rationalWallGenericMap
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((X.germToFunctionField N.U).hom.comp eval)) ≫
      wallAffineChart K w N.side = _
  rw [hEval]
  have hSide : N.side = 0 ∨ N.side = 1 := by omega
  rcases hSide with hSide | hSide
  · rw [hSide, if_pos rfl]
  · rw [hSide, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    exact (wallAffineChart_eval_inv K v hv w).symm

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ReciprocalRationalWallChartMaps
import Uniruledness.AbelianCover.DominantSeparatedMorphismEquality

/-!
# Gluing local rational-coordinate maps to the projective line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
  (g : X ⟶ Spec (CommRingCat.of K)) (w : WallIndex) {v : X.functionField}

/-- The generic-point morphism of an integral scheme is dominant. -/
theorem genericPoint_map_dominant (X : Scheme.{u}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  apply (isDominant_iff _).mpr
  intro x
  have hη : {genericPoint X} ⊆ Set.range (X.fromSpecStalk (genericPoint X)) := by
    intro y hy
    have hy' : y = genericPoint X := Set.mem_singleton_iff.mp hy
    exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint.trans hy'.symm⟩
  have hC := closure_mono hη
  have hG : closure {genericPoint X} = Set.univ := genericPoint_spec X
  rw [hG] at hC
  exact hC (Set.mem_univ x)

variable (N : ∀ x : X, ReciprocalRationalAffineNeighborhood X v x)

/-- The chosen affine rational neighborhoods form an actual open cover. -/
def rationalWallNeighborhoodCover : X.OpenCover where
  I₀ := X
  X x := Spec Γ(X,(N x).U)
  f x := (N x).affine.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,fun _ => inferInstance⟩
    intro x
    have hx : x ∈ Set.range (N x).affine.fromSpec := by
      rw [(N x).affine.range_fromSpec]
      exact (N x).mem
    exact ⟨x,hx⟩

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local maps are equal on every overlap, since they agree at the
generic point and the target is separated. -/
theorem rationalWallNeighborhoodMap_gluing (hv : v ≠ 0) (x y : X) :
    pullback.fst (N x).affine.fromSpec (N y).affine.fromSpec ≫
      rationalWallNeighborhoodMap K g w (N x) =
    pullback.snd (N x).affine.fromSpec (N y).affine.fromSpec ≫
      rationalWallNeighborhoodMap K g w (N y) := by
  let i := (N x).affine.fromSpec
  let j := (N y).affine.fromSpec
  let P := pullback i j
  let p := pullback.fst i j
  let q := pullback.snd i j
  letI : Nonempty (N x).U := ⟨⟨x,(N x).mem⟩⟩
  letI : Nonempty (N y).U := ⟨⟨y,(N y).mem⟩⟩
  let ηi := Spec.map (X.germToFunctionField (N x).U)
  let ηj := Spec.map (X.germToFunctionField (N y).U)
  have hxi : genericPoint X ∈ (N x).U :=
    ((genericPoint_spec X).mem_open_set_iff (N x).U.isOpen).mpr (by simpa using ‹Nonempty (N x).U›)
  have hyj : genericPoint X ∈ (N y).U :=
    ((genericPoint_spec X).mem_open_set_iff (N y).U.isOpen).mpr (by simpa using ‹Nonempty (N y).U›)
  have hi : ηi ≫ i = X.fromSpecStalk (genericPoint X) := (N x).affine.fromSpecStalk_eq_fromSpecStalk hxi
  have hj : ηj ≫ j = X.fromSpecStalk (genericPoint X) := (N y).affine.fromSpecStalk_eq_fromSpecStalk hyj
  let ηP : Spec X.functionField ⟶ P := pullback.lift ηi ηj (hi.trans hj.symm)
  letI : IsOpenImmersion i := inferInstance
  letI : IsOpenImmersion j := inferInstance
  letI : IsOpenImmersion p := inferInstance
  letI : IsOpenImmersion (p ≫ i) := IsOpenImmersion.comp p i
  letI : IsReduced P := isReduced_of_isOpenImmersion (p ≫ i)
  have hηcomp : ηP ≫ (p ≫ i) = X.fromSpecStalk (genericPoint X) := by
    rw [← Category.assoc, pullback.lift_fst, hi]
  letI : IsDominant (ηP ≫ (p ≫ i)) := hηcomp.symm ▸ genericPoint_map_dominant X
  letI : IsDominant ηP := IsDominant.of_comp_of_isOpenImmersion ηP (p ≫ i)
  letI : IsSeparated (wallStructureMap K w) := wallStructureMap_separated K w
  let f₁ := p ≫ rationalWallNeighborhoodMap K g w (N x)
  let f₂ := q ≫ rationalWallNeighborhoodMap K g w (N y)
  have hf₁ : f₁ ≫ wallStructureMap K w = p ≫ i ≫ g := by
    rw [show f₁ = p ≫ rationalWallNeighborhoodMap K g w (N x) from rfl,
      Category.assoc, rationalWallNeighborhoodMap_over]
  have hf₂ : f₂ ≫ wallStructureMap K w = p ≫ i ≫ g := by
    rw [show f₂ = q ≫ rationalWallNeighborhoodMap K g w (N y) from rfl,
      Category.assoc, rationalWallNeighborhoodMap_over, ← Category.assoc,
      ← pullback.condition, Category.assoc]
  have heq : ηP ≫ f₁ = ηP ≫ f₂ := by
    change ηP ≫ p ≫ rationalWallNeighborhoodMap K g w (N x) =
      ηP ≫ q ≫ rationalWallNeighborhoodMap K g w (N y)
    rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd,
      rationalWallNeighborhoodMap_generic K g w (N x) hv,
      rationalWallNeighborhoodMap_generic K g w (N y) hv]
  exact separatedMorphism_eq_of_dominant_comp (p ≫ i ≫ g) (wallStructureMap K w)
    f₁ f₂ hf₁ hf₂ ηP heq

/-- The selected affine charts glue to an actual scheme morphism. -/
def rationalWallMapOfNeighborhoods (hv : v ≠ 0) : X ⟶ wallCurve K w :=
  (rationalWallNeighborhoodCover N).glueMorphisms
    (fun x => rationalWallNeighborhoodMap K g w (N x))
    (rationalWallNeighborhoodMap_gluing K g w N hv)

theorem rationalWallMapOfNeighborhoods_restrict (hv : v ≠ 0) (x : X) :
    (N x).affine.fromSpec ≫ rationalWallMapOfNeighborhoods K g w N hv =
      rationalWallNeighborhoodMap K g w (N x) :=
  (rationalWallNeighborhoodCover N).ι_glueMorphisms _ _ x

/-- Its restriction to the generic point is the original rational map. -/
theorem rationalWallMapOfNeighborhoods_generic (hv : v ≠ 0) :
    X.fromSpecStalk (genericPoint X) ≫ rationalWallMapOfNeighborhoods K g w N hv =
      rationalWallGenericMap K g w v := by
  let x := genericPoint X
  letI : Nonempty (N x).U := ⟨⟨x,(N x).mem⟩⟩
  have hη : Spec.map (X.germToFunctionField (N x).U) ≫ (N x).affine.fromSpec =
      X.fromSpecStalk (genericPoint X) := (N x).affine.fromSpecStalk_eq_fromSpecStalk (N x).mem
  rw [← hη, Category.assoc, rationalWallMapOfNeighborhoods_restrict]
  exact rationalWallNeighborhoodMap_generic K g w (N x) hv


set_option backward.isDefEq.respectTransparency false in
/-- The glued map commutes with the given structure morphism. -/
theorem rationalWallMapOfNeighborhoods_over (hv : v ≠ 0) :
    rationalWallMapOfNeighborhoods K g w N hv ≫ wallStructureMap K w = g := by
  apply (rationalWallNeighborhoodCover N).hom_ext
  intro x
  change X at x
  change (N x).affine.fromSpec ≫ rationalWallMapOfNeighborhoods K g w N hv ≫
      wallStructureMap K w = (N x).affine.fromSpec ≫ g
  rw [← Category.assoc, rationalWallMapOfNeighborhoods_restrict,
    rationalWallNeighborhoodMap_over]

/-- A nonzero rational function on an integral scheme with valuation
rings as stalks extends to an actual morphism to the geometric
projective line. -/
theorem rationalWallMap_exists_of_valuation_stalks (hv : v ≠ 0)
    (h : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    ∃ f : X ⟶ wallCurve K w, f ≫ wallStructureMap K w = g ∧
      X.fromSpecStalk (genericPoint X) ≫ f = rationalWallGenericMap K g w v := by
  let N := fun x => Classical.choice (reciprocalRationalAffineNeighborhood_nonempty X v x (h x))
  exact ⟨rationalWallMapOfNeighborhoods K g w N hv,
    rationalWallMapOfNeighborhoods_over K g w N hv,
    rationalWallMapOfNeighborhoods_generic K g w N hv⟩

end

end Uniruledness.AbelianCover

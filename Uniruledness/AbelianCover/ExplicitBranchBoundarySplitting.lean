import Uniruledness.AbelianCover.ExplicitBranchBoundary
import Uniruledness.AbelianCover.SplitAffineRestriction

/-!
# Split the explicit affine character models along the ray-zero boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

abbrev hBranchBoundaryQuotient (j : Fin 3) :=
  MvPolynomial (Fin 3) K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) K)}

def hBranchBoundaryRestriction (i : MaximalChart) (j : Fin 3) :
    ChartRing K (chartFacets i) →+* hBranchBoundaryQuotient K j :=
  (Ideal.Quotient.mk _).comp (maximalChartRingEquiv K i).toRingHom

theorem hBranchBoundaryRestriction_eq_one (i : MaximalChart) (j : Fin 3)
    (hj : chartFacet i j = 0) (b : Fin 4) :
    hBranchBoundaryRestriction K i j ((hBranchSection K b).onChart i) = 1 :=
  hBranchSection_map_eq_one_on_rayZero b i j hj (Ideal.Quotient.mk _)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

/-- On every toric chart meeting the zero boundary, restriction of the
explicit character algebra to the boundary gives 27 copies of its chart. -/
theorem hBranchBoundaryRestriction_split (i : MaximalChart) (j : Fin 3)
    (hj : chartFacet i j = 0) {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    let S := hBranchBoundaryQuotient K j
    let s (b : Fin 4) := (hBranchSection K b).onChart i
    ∃ e : pullback (Spec.map (CommRingCat.ofHom (hBranchBoundaryRestriction K i j)))
          (Spec.map (CommRingCat.ofHom (algebraMap _ (BranchAlgebra s)))) ≅
          (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)),
      ∀ b : ULift.{u} CoverCharacter,
        Sigma.ι _ b ≫ e.inv ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of S)) := by
  let S := hBranchBoundaryQuotient K j
  let s (b : Fin 4) := (hBranchSection K b).onChart i
  let f := hBranchBoundaryRestriction K i j
  have hEq : f ∘ s = algebraMap K S ∘ (fun _ => 1) := by
    funext b
    exact (hBranchBoundaryRestriction_eq_one K i j hj b).trans (map_one _).symm
  refine ⟨branchRestrictionSplitIso f s (fun _ => 1) (fun _ => one_ne_zero) hEq hζ, ?_⟩
  exact branchRestrictionSplitIso_component_comp f s (fun _ => 1) (fun _ => one_ne_zero) hEq hζ

end

end Uniruledness.AbelianCover

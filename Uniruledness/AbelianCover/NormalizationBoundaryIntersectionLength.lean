import Uniruledness.AbelianCover.ExplicitNormalizationAffineFibers
import Uniruledness.AppendixA.FixedIntersections

/-!
# Length of the finite pullback of a toric fixed boundary intersection
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationFixedIntersectionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scheme-theoretic pullback of a maximal-cone boundary intersection
has coordinate-ring length 27 over the coefficient field. -/
theorem hBranchNormalization_maximalBoundaryIntersection_length (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let b := boundaryIntersectionInclusion K (chartFacets i)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let R := BranchAlgebra ((maximalChartOriginEvaluation K i).toRingHom ∘ hBranchChartSections K i)
    ∃ e : pullback b p ≅ Spec (CommRingCat.of R),
      e.inv ≫ pullback.fst b p ≫ b ≫ toricStructureMap K =
        Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧ Module.finrank K R = 27 := by
  let b := boundaryIntersectionInclusion K (chartFacets i)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let q := (maximalChartOriginEvaluation K i).toRingHom
  let z := Spec.map (CommRingCat.ofHom q) ≫ maximalChartInclusion K i
  obtain ⟨d, hd, hz⟩ := maximalBoundaryIntersection_spec_with_origin K i
  obtain ⟨e, he, hRank⟩ := hBranchNormalization_affineFiber K i hζ q
  have hz' : z = d.symm.hom ≫ b := hz.symm
  have hSq : IsPullback (pullback.fst z p ≫ d.inv) (pullback.snd z p) b p :=
    (IsPullback.of_hasPullback z p).of_iso (Iso.refl _) d.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using hz') (by simp)
  let a := hSq.isoPullback
  refine ⟨a.symm ≪≫ e, ?_, hRank⟩
  change e.inv ≫ a.hom ≫ pullback.fst b p ≫ b ≫ toricStructureMap K = _
  have ha : a.hom ≫ pullback.fst b p = pullback.fst z p ≫ d.inv :=
    hSq.isoPullback_hom_fst
  calc
    _ = e.inv ≫ (a.hom ≫ pullback.fst b p) ≫ d.hom := by rw [hd, Category.assoc]
    _ = e.inv ≫ pullback.fst z p := by rw [ha, Category.assoc, d.inv_hom_id, Category.comp_id]
    _ = _ := he

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ConstantBranchSections
import Uniruledness.AbelianCover.ExplicitNormalizationAffineFibers

/-!
# Split geometric fibers away from the branch equations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance splitAffineFiberIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]
variable {F : Type u} [Field F] [IsAlgClosed F]

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary field-valued point over an algebraically closed field
where all four branch equations are nonzero has a split 27-sheet fiber. -/
theorem hBranchNormalization_affineFiber_split (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (q : ChartRing K (chartFacets i) →+* F) (hq : ∀ j, q (hBranchChartSections K i j) ≠ 0)
    {ξ : F} (hξ : IsPrimitiveRoot ξ 3) :
    let f := Spec.map (CommRingCat.ofHom q) ≫ maximalChartInclusion K i
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ e : pullback f p ≅ Spec (CommRingCat.of (CoverCharacter → F)),
      e.inv ≫ pullback.fst f p =
        Spec.map (CommRingCat.ofHom (algebraMap F (CoverCharacter → F))) := by
  let s := q ∘ hBranchChartSections K i
  let B := BranchAlgebra s
  let A := CoverCharacter → F
  obtain ⟨e, he, _⟩ := hBranchNormalization_affineFiber K i hζ q
  let E : B ≃ₐ[F] A :=
    (show algebraMap F F ∘ s = s from funext (fun _ => rfl)) ▸
      constantBranchAlgebraEquiv (R := F) s hq hξ
  let b : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
    Scheme.Spec.mapIso E.symm.toRingEquiv.toCommRingCatIso.op
  refine ⟨e ≪≫ b, ?_⟩
  change Spec.map (CommRingCat.ofHom E.toRingHom) ≫ e.inv ≫ pullback.fst _ _ = _
  rw [he, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext E.commutes)

end

end Uniruledness.AbelianCover

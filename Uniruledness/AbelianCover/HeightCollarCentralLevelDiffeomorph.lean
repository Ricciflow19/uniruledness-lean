import Uniruledness.AbelianCover.FullLowerHeightCollarRetraction
import Uniruledness.AbelianCover.RegularLevelManifold

/-! The smooth central section of a height product collar identifies
its marked boundary model with the full regular level. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

variable {I M P D H : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold (J (I → ℝ)) ∞ M]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] {K : ModelWithCorners ℝ D H}
  {f : M → ℝ} {a : ℝ} {d : ℕ}

/-- The central-level homeomorphism of a product collar is a
diffeomorphism in every specified regular-level atlas. -/
def HeightProductCollar.centralLevelDiffeomorph
    (C : HeightProductCollar (J (I → ℝ)) K (P := P) f a)
    (A : RegularLevelAtlas (I := I) f a d) :
    letI := A.chartedSpace
    P ≃ₘ^∞⟮K, J (Fin d → ℝ)⟯ {x : M // f x = a} := by
  let := A.chartedSpace
  let F := C.centralLevelHomeomorph
  let q (y : {x : M // f x = a}) : C.region := ⟨y.val, C.covers_level y.val y.property⟩
  have hq : ContMDiff (J (Fin d → ℝ)) (J (I → ℝ)) ∞ q :=
    (ContMDiff.subtypeVal_comp_iff C.region q).mp A.contMDiff_subtype_val
  refine { toEquiv := F.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply (A.contMDiff_into_iff K F).mpr
    exact contMDiff_subtype_val.comp
      (C.identify.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  · exact contMDiff_fst.comp (C.identify.symm.contMDiff.comp hq)

end

end Uniruledness.AbelianCover

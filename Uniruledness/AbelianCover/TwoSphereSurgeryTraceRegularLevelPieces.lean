import Uniruledness.AbelianCover.TwoSphereSurgeryTraceLevelSmoothCoordinates
import Uniruledness.AbelianCover.CircleSurgeryTraceRegularLevelPieces
import Uniruledness.AbelianCover.OpenOverlapLevelHomeomorphism
import Uniruledness.AbelianCover.RegularLevelOpenParametrization

/-! The three types of marked trace pieces carry their native
smooth structures in any regular-level atlas of the trace. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev HandleModel := Euc 3 × Euc 4
private abbrev LowerModel := (𝓡 2).prod (J (Euc 4))
private abbrev UpperModel := (J (Euc 3)).prod (𝓡 3)

variable {I W : Type} [Fintype I] [DecidableEq I] [TopologicalSpace W]
  [ChartedSpace (I → ℝ) W] [IsManifold (J (I → ℝ)) ∞ W] {F : W → ℝ} {d : ℕ}

/-- The negative handle level has the native smooth structure of
the framed lower disk. -/
theorem RegularLevelAtlas.twoSphereSurgeryTraceLowerDisk_isLocalDiffeomorph
    {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (ht : -τ ∈ Ioo l u)
    (A : RegularLevelAtlas (I := I) F (-τ) d) :
    let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
    ∀ (i : Y → W) (_ : IsLocalDiffeomorph (J (HandleModel)) (J (I → ℝ)) ∞ i)
      (_ : IsOpenEmbedding i) (hF : ∀ y, F (i y) = quadraticMorseFunction y.val),
      letI := A.chartedSpace
      IsLocalDiffeomorph (LowerModel) (J (Fin d → ℝ)) ∞
        (fun x : twoSphereSurgeryTraceLowerDisk b =>
          (⟨i (twoSphereSurgeryTraceLowerHandleLevel hτ hb ht x).val, (hF _).trans
              (twoSphereSurgeryTraceLowerHandleLevel hτ hb ht x).property⟩ : {z // F z = -τ})) := by
  intro Y i hI hEmb hF
  let := A.chartedSpace
  let D := twoSphereSurgeryTraceLowerHandleLevel hτ hb ht
  let φ (x : twoSphereSurgeryTraceLowerDisk b) : Y := (D x).val
  let ψ (x : twoSphereSurgeryTraceLowerDisk b) : {z // F z = -τ} := ⟨i (φ x), (hF _).trans (D x).property⟩
  have hψ : IsOpenEmbedding ψ :=
    (openEmbedding_heightFiber hEmb (fun y : Y => quadraticMorseFunction y.val) F hF (-τ)).comp D.isOpenEmbedding
  obtain ⟨O, k, hk, hO, hK⟩ := exists_twoSphereSurgeryTraceLowerHandleLevel_retraction hτ hb ht
  exact A.isLocalDiffeomorph_of_pieceParametrization i hI hEmb.injective φ
    (twoSphereSurgeryTraceLowerHandleLevel_contMDiff hτ hb ht) ψ hψ (fun _ => rfl) O k hk hO hK

/-- The positive handle level has the native smooth structure of
the upper cap. -/
theorem RegularLevelAtlas.twoSphereSurgeryTraceUpperCap_isLocalDiffeomorph
    {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (ht : τ ∈ Ioo l u)
    (A : RegularLevelAtlas (I := I) F τ d) :
    let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
    ∀ (i : Y → W) (_ : IsLocalDiffeomorph (J (HandleModel)) (J (I → ℝ)) ∞ i)
      (_ : IsOpenEmbedding i) (hF : ∀ y, F (i y) = quadraticMorseFunction y.val),
      letI := A.chartedSpace
      IsLocalDiffeomorph (UpperModel) (J (Fin d → ℝ)) ∞
        (fun x : twoSphereSurgeryCap b =>
          (⟨i (twoSphereSurgeryTraceUpperHandleLevel hτ hb ht x).val, (hF _).trans
              (twoSphereSurgeryTraceUpperHandleLevel hτ hb ht x).property⟩ : {z // F z = τ})) := by
  intro Y i hI hEmb hF
  let := A.chartedSpace
  let D := twoSphereSurgeryTraceUpperHandleLevel hτ hb ht
  let φ (x : twoSphereSurgeryCap b) : Y := (D x).val
  let ψ (x : twoSphereSurgeryCap b) : {z // F z = τ} := ⟨i (φ x), (hF _).trans (D x).property⟩
  have hψ : IsOpenEmbedding ψ :=
    (openEmbedding_heightFiber hEmb (fun y : Y => quadraticMorseFunction y.val) F hF τ).comp D.isOpenEmbedding
  obtain ⟨O, k, hk, hO, hK⟩ := exists_twoSphereSurgeryTraceUpperHandleLevel_retraction hτ hb ht
  exact A.isLocalDiffeomorph_of_pieceParametrization i hI hEmb.injective φ
    (twoSphereSurgeryTraceUpperHandleLevel_contMDiff hτ hb ht) ψ hψ (fun _ => rfl) O k hk hO hK

end

end Uniruledness.AbelianCover

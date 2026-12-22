import Uniruledness.AbelianCover.CircleSurgeryTraceLevelSmoothCoordinates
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
private abbrev OutsideModel (n : ℕ) := ℝ × Euc (n + 2)
private abbrev HandleModel (n : ℕ) := ℂ × Euc (n + 1)
private abbrev LowerModel (n : ℕ) := (𝓡 1).prod (J (Euc (n + 1)))
private abbrev UpperModel (n : ℕ) := (J ℂ).prod (𝓡 n)

variable {I W : Type} [Fintype I] [DecidableEq I] [TopologicalSpace W]
  [ChartedSpace (I → ℝ) W] [IsManifold (J (I → ℝ)) ∞ W] {F : W → ℝ} {d n : ℕ}

/-- The exterior slice is a smooth open piece of the regular
level with the original exterior manifold model. -/
theorem RegularLevelAtlas.circleSurgeryTraceOutside_isLocalDiffeomorph
    {M : Type} [TopologicalSpace M] [ChartedSpace (Euc (n + 2)) M]
    [IsManifold (J (Euc (n + 2))) ∞ M]
    {l u t : ℝ} (ht : t ∈ Ioo l u) (A : RegularLevelAtlas (I := I) F t d) :
    let X := circleSurgeryTraceOutside M l u
    letI : ChartedSpace (OutsideModel n) (ℝ × M) := productSelfChartedSpace
    ∀ (i : X → W) (_ : IsLocalDiffeomorph (J (OutsideModel n)) (J (I → ℝ)) ∞ i)
      (_ : IsOpenEmbedding i) (hF : ∀ x, F (i x) = x.val.1),
      letI := A.chartedSpace
      IsLocalDiffeomorph (J (Euc (n + 2))) (J (Fin d → ℝ)) ∞
        (fun x : M =>
          (⟨i (circleSurgeryTraceOutsideLevel l u t ht x).val, (hF _).trans
              (circleSurgeryTraceOutsideLevel l u t ht x).property⟩ : {z // F z = t})) := by
  intro X
  let : ChartedSpace (OutsideModel n) (ℝ × M) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel n)) ∞ (ℝ × M) := by
    rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ M
  intro i hI hEmb hF
  let := A.chartedSpace
  let D := circleSurgeryTraceOutsideLevel (M := M) l u t ht
  let φ (x : M) : X := (D x).val
  let ψ (x : M) : {z // F z = t} := ⟨i (φ x), (hF _).trans (D x).property⟩
  have hψ : IsOpenEmbedding ψ :=
    (openEmbedding_heightFiber hEmb (fun x : X => x.val.1) F hF t).comp D.isOpenEmbedding
  have hφ : ContMDiff (J (Euc (n + 2))) (J (OutsideModel n)) ∞ φ := by
    apply (ContMDiff.subtypeVal_comp_iff X φ).mp
    rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  let O : Opens X := ⟨univ, isOpen_univ⟩
  let k (x : O) := x.val.val.2
  have hk : ContMDiff (J (OutsideModel n)) (J (Euc (n + 2))) ∞ k := by
    have hS : ContMDiff (J (OutsideModel n)) (J (Euc (n + 2))) ∞ (Prod.snd : ℝ × M → M) := by
      rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
      exact contMDiff_snd
    exact hS.comp ((_root_.contMDiff_subtype_val (U := X)).comp (_root_.contMDiff_subtype_val (U := O)))
  exact A.isLocalDiffeomorph_of_pieceParametrization i hI hEmb.injective φ hφ ψ hψ
    (fun _ => rfl) O k hk (fun _ => mem_univ _) (fun _ => rfl)

/-- The negative handle level has the native smooth structure of
the framed lower disk. -/
theorem RegularLevelAtlas.circleSurgeryTraceLowerDisk_isLocalDiffeomorph
    {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (ht : -τ ∈ Ioo l u)
    (A : RegularLevelAtlas (I := I) F (-τ) d) :
    let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
    ∀ (i : Y → W) (_ : IsLocalDiffeomorph (J (HandleModel n)) (J (I → ℝ)) ∞ i)
      (_ : IsOpenEmbedding i) (hF : ∀ y, F (i y) = quadraticMorseFunction y.val),
      letI := A.chartedSpace
      IsLocalDiffeomorph (LowerModel n) (J (Fin d → ℝ)) ∞
        (fun x : circleSurgeryTraceLowerDisk n b =>
          (⟨i (circleSurgeryTraceLowerHandleLevel hτ hb ht x).val, (hF _).trans
              (circleSurgeryTraceLowerHandleLevel hτ hb ht x).property⟩ : {z // F z = -τ})) := by
  intro Y i hI hEmb hF
  let := A.chartedSpace
  let D := circleSurgeryTraceLowerHandleLevel (n := n) hτ hb ht
  let φ (x : circleSurgeryTraceLowerDisk n b) : Y := (D x).val
  let ψ (x : circleSurgeryTraceLowerDisk n b) : {z // F z = -τ} := ⟨i (φ x), (hF _).trans (D x).property⟩
  have hψ : IsOpenEmbedding ψ :=
    (openEmbedding_heightFiber hEmb (fun y : Y => quadraticMorseFunction y.val) F hF (-τ)).comp D.isOpenEmbedding
  obtain ⟨O, k, hk, hO, hK⟩ := exists_circleSurgeryTraceLowerHandleLevel_retraction (n := n) hτ hb ht
  exact A.isLocalDiffeomorph_of_pieceParametrization i hI hEmb.injective φ
    (circleSurgeryTraceLowerHandleLevel_contMDiff hτ hb ht) ψ hψ (fun _ => rfl) O k hk hO hK

/-- The positive handle level has the native smooth structure of
the upper cap. -/
theorem RegularLevelAtlas.circleSurgeryTraceUpperCap_isLocalDiffeomorph
    {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b) (ht : τ ∈ Ioo l u)
    (A : RegularLevelAtlas (I := I) F τ d) :
    let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
    ∀ (i : Y → W) (_ : IsLocalDiffeomorph (J (HandleModel n)) (J (I → ℝ)) ∞ i)
      (_ : IsOpenEmbedding i) (hF : ∀ y, F (i y) = quadraticMorseFunction y.val),
      letI := A.chartedSpace
      IsLocalDiffeomorph (UpperModel n) (J (Fin d → ℝ)) ∞
        (fun x : circleSurgeryCap n b =>
          (⟨i (circleSurgeryTraceUpperHandleLevel hτ hb ht x).val, (hF _).trans
              (circleSurgeryTraceUpperHandleLevel hτ hb ht x).property⟩ : {z // F z = τ})) := by
  intro Y i hI hEmb hF
  let := A.chartedSpace
  let D := circleSurgeryTraceUpperHandleLevel (n := n) hτ hb ht
  let φ (x : circleSurgeryCap n b) : Y := (D x).val
  let ψ (x : circleSurgeryCap n b) : {z // F z = τ} := ⟨i (φ x), (hF _).trans (D x).property⟩
  have hψ : IsOpenEmbedding ψ :=
    (openEmbedding_heightFiber hEmb (fun y : Y => quadraticMorseFunction y.val) F hF τ).comp D.isOpenEmbedding
  obtain ⟨O, k, hk, hO, hK⟩ := exists_circleSurgeryTraceUpperHandleLevel_retraction (n := n) hτ hb ht
  exact A.isLocalDiffeomorph_of_pieceParametrization i hI hEmb.injective φ
    (circleSurgeryTraceUpperHandleLevel_contMDiff hτ hb ht) ψ hψ (fun _ => rfl) O k hk hO hK

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.FiniteIndexTwoCommonLevelSurgery
import Uniruledness.AbelianCover.IndexTwoMorseFamilyFramedCover
import Uniruledness.AbelianCover.FramedCircleFamilyCoverTransport
import Uniruledness.AbelianCover.MarkedRegularLevelDiffeomorphisms
import Uniruledness.AbelianCover.FramedCircleFamilyCoreNormalGenerators
import Uniruledness.AbelianCover.RelatorSlidesInTrivialPresentation

/-! Identify the actual family surgery of a consecutive index-two band
with its two original marked regular levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ
private abbrev L := J (Fin 6 → ℝ)
private abbrev H := J (Euc 6)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {I M ι : Type} [Fintype I] [DecidableEq I] [Finite ι] [Nonempty ι]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- A finite family of mutually disjoint framed circle attachments
presents the actual marked upper level, with all cap overlaps exact. If the lower level is connected and the upper
level simply connected, the same actual frames normally generate and
admit the algebraic relator slides. -/
def HasFramedCircleFamilySurgeryBetweenMarkedLevels
    (f : M → ℝ) (l u : ℝ) (A₀ : RegularLevelAtlas (I := I) f l 6)
    (A₁ : RegularLevelAtlas (I := I) f u 6) : Prop :=
  let X := {x // f x = l}
  let Y := {x // f x = u}
  letI := A₀.chartedSpace
  letI := A₁.chartedSpace
  letI := realLinearChartedSpace (M := X) levCoordinates
  letI := realLinearChartedSpace (M := Y) levCoordinates
  ∃ (T : ι → FramedInteriorCircleTube H X 5) (a b : ℝ),
    0 < a ∧ a < b ∧ (∀ i, b < (T i).radius) ∧
    Pairwise (fun i j => Disjoint (T i).tube.target (T j).tube.target) ∧
    ∃ (ρ : ι → X → ℝ) (hρ : ∀ i, Continuous (ρ i)),
      (∀ i p v, ‖v‖ ≤ b → ρ i ((T i).tube (p, v)) = ‖v‖) ∧
      (∀ i t, t ≤ b → ρ i ⁻¹' Iio t = (T i).tube '' (univ ×ˢ ball (0 : Euc 5) t)) ∧
      (∀ i, EqOn (ρ i) (fun _ => b) (T i).tube.targetᶜ) ∧
      Nonempty (FramedCircleFamilySurgeryCover T a b (circleFamilySurgeryExterior a hρ) Y) ∧
      (PathConnectedSpace X → SimplyConnectedSpace Y → ∀ (o : X) (r : ∀ i, Path o ((T i).core 1)),
        let W := range (fun i => transportedLoop (r i) (fundamentalCircleLoop.map (T i).core.continuous))
        Subgroup.normalClosure W = ⊤ ∧
          ∀ w : FundamentalGroup X o, Relation.ReflTransGen (RelatorSlide W) 1 w)

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Turn a consecutive finite index-two band into circle surgeries on
its original incoming regular level, with the original outgoing regular
level as the simultaneous surgery result. -/
theorem exists_framed_circle_family_surgery_between_marked_index_two_levels
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7)
    {l c a u : ℝ} (hlc : l < c) (hca : c < a)
    (p : ι → M) (hp : Injective p)
    (hVal : ∀ i, f (p i) ∈ Ioo a u)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) R f (p i) = 0)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = 2)
    (hOnly : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → x ∈ range p)
    (A₀ : RegularLevelAtlas (I := I) f l 6) (A₁ : RegularLevelAtlas (I := I) f u 6) :
    HasFramedCircleFamilySurgeryBetweenMarkedLevels (ι := ι) f l u A₀ A₁ := by
  obtain ⟨g, hg, hCg, hCritG, hValueG, hOther, _, ⟨K, hK, hEq, hFK, hGK⟩, hCommon⟩ :=
    exists_common_level_surgery_of_finite_index_two_band f hf hCompact hFinite hDistinct hMorse hDim
      hlc hca p hp hVal hCrit hIndex hOnly
  obtain ⟨t, ht, htMax, A, B, _, T, _, hDisj, _, r, s, hr, hrs, hRad, ρ, hρ, hCut, S, _⟩ :=
    hCommon.exists_framedFamilyCover
  have hla : l < a - t := by linarith [htMax.trans_le (min_le_left (a - l) (u - a))]
  have hau : a + t < u := by linarith [htMax.trans_le (min_le_right (a - l) (u - a))]
  have hReg (x : M) (hx : g x ∈ Icc l u) (hne : g x ≠ a) : mfderiv (J (I → ℝ)) R g x ≠ 0 := by
    intro hc
    have hfC : mfderiv (J (I → ℝ)) R f x = 0 :=
      show x ∈ {y | mfderiv (J (I → ℝ)) R f y = 0} from hCritG ▸ (show x ∈ {y | mfderiv (J (I → ℝ)) R g y = 0} from hc)
    by_cases h : x ∈ range p
    · obtain ⟨i, rfl⟩ := h
      exact hne (hValueG i)
    · exact h (hOnly x ((hOther x hfC h) ▸ hx) hfC)
  have hRegL (x : M) (hx : g x = l) : mfderiv (J (I → ℝ)) R g x ≠ 0 :=
    hReg x (hx.symm ▸ ⟨le_rfl, (hla.trans (by linarith : a - t < a + t)).le.trans hau.le⟩)
      (fun he => (show l < a by linarith).ne (hx.symm.trans he))
  have hRegU (x : M) (hx : g x = u) : mfderiv (J (I → ℝ)) R g x ≠ 0 :=
    hReg x (hx.symm ▸ ⟨(hla.trans (by linarith : a - t < a + t)).le.trans hau.le, le_rfl⟩)
      (fun he => (show a < u by linarith).ne (he.symm.trans hx))
  obtain ⟨C₀⟩ := exists_regularLevelAtlas g l 6 hDim hg hRegL
  obtain ⟨C₁⟩ := exists_regularLevelAtlas g u 6 hDim hg hRegU
  obtain ⟨Dg₀⟩ := exists_regularLevelDiffeomorph_of_compact_critical_free_height_band hg hCg
    (hCritG.symm ▸ hFinite) hla.le
    (fun x hx => hReg x ⟨hx.1, hx.2.trans (by linarith)⟩ (fun he => by rw [he] at hx; linarith [hx.2])) C₀ A
  obtain ⟨Dg₁⟩ := exists_regularLevelDiffeomorph_of_compact_critical_free_height_band hg hCg
    (hCritG.symm ▸ hFinite) hau.le
    (fun x hx => hReg x ⟨hx.1.trans' (by linarith), hx.2⟩ (fun he => by rw [he] at hx; linarith [hx.1])) B C₁
  have hEqL (x : M) : f x = l ↔ g x = l := by
    by_cases hx : x ∈ K
    · exact iff_of_false (hFK hx).1.ne' (hGK hx).1.ne'
    · rw [hEq hx]
  have hEqU (x : M) : g x = u ↔ f x = u := by
    by_cases hx : x ∈ K
    · exact iff_of_false (hGK hx).2.ne (hFK hx).2.ne
    · rw [hEq hx]
  let X := {x // f x = l}
  let Y := {x // f x = u}
  let X' := {x // g x = a - t}
  let Y' := {x // g x = a + t}
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  let := C₀.chartedSpace
  let := C₁.chartedSpace
  let := A.chartedSpace
  let := B.chartedSpace
  let := A₀.isManifold
  let := A₁.isManifold
  let := A.isManifold
  let := B.isManifold
  let D₀ := (A₀.diffeomorphOfEqualLevel C₀ hEqL).trans Dg₀
  let D₁ := Dg₁.trans (C₁.diffeomorphOfEqualLevel A₁ hEqU)
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) levCoordinates
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) levCoordinates
  let DX' := diffeomorphToRealLinearChartedSpace (M := X') (n := ∞) levCoordinates
  let DY' := diffeomorphToRealLinearChartedSpace (M := Y') (n := ∞) levCoordinates
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace (M := X') levCoordinates
  let := realLinearChartedSpace (M := Y') levCoordinates
  let := realLinearChartedSpace_isManifold (M := X') (n := ∞) levCoordinates
  let F := (DX.symm.trans D₀).trans DX'
  let E := (DY'.symm.trans D₁).trans DY
  let : CompactSpace X' := isCompact_iff_compactSpace.mp (by simpa only [Icc_self] using hCg (a - t) (a - t))
  let T' (i : ι) := (T i).map_to_diffeomorph F.symm
  let σ (i : ι) := ρ i ∘ F
  have hσ (i : ι) : Continuous (σ i) := (hρ i).comp F.continuous
  have hCoord (i : ι) (z : Circle × Euc 5) : F ((T' i).tube z) = (T i).tube z := F.apply_symm_apply _
  have hTarget (i : ι) : (T' i).tube.target = F ⁻¹' (T i).tube.target := by
    ext x
    rw [← (T' i).tube.image_source_eq_target, ← (T i).tube.image_source_eq_target]
    have hSrc : (T' i).tube.source = (T i).tube.source := by rw [(T' i).tube_source, (T i).tube_source]; rfl
    rw [hSrc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hCoord i z).symm⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, F.injective ((hCoord i z).trans he)⟩
  have hDisj' : Pairwise (fun i j => Disjoint (T' i).tube.target (T' j).tube.target) := by
    intro i j hij
    rw [hTarget, hTarget]
    exact (hDisj hij).preimage F
  have hRadius (i : ι) (p : Circle) (v : Euc 5) (hv : ‖v‖ ≤ s) : σ i ((T' i).tube (p, v)) = ‖v‖ :=
    (congrArg (ρ i) (hCoord i (p, v))).trans ((hCut i).1 p v hv)
  have hBelow (i : ι) (v : ℝ) (hv : v ≤ s) :
      σ i ⁻¹' Iio v = (T' i).tube '' (univ ×ˢ ball (0 : Euc 5) v) := by
    ext x
    change F x ∈ ρ i ⁻¹' Iio v ↔ _
    rw [(hCut i).2.1 v hv]
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, F.injective ((hCoord i z).trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hCoord i z).symm⟩
  have hOff (i : ι) : EqOn (σ i) (fun _ => s) (T' i).tube.targetᶜ := by
    rw [hTarget]
    intro x hx
    exact (hCut i).2.2 hx
  obtain ⟨S', _, _⟩ := exists_mapped_framed_circle_family_surgery_cover T T' F E hCoord
    (circleFamilySurgeryExterior r hρ) (circleFamilySurgeryExterior r hσ) (fun _ => Iff.rfl) S
  refine ⟨T', r, s, hr, hrs, hRad, hDisj', σ, hσ, hRadius, hBelow, hOff, ⟨S'⟩, ?_⟩
  intro hPath hSC o k
  let : PathConnectedSpace X := hPath
  let : SimplyConnectedSpace Y := hSC
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (Euc 6) X
  obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (E := Euc 5) (x := 0) (r := 1)).mpr zero_le_one
  have hNormal := S'.normalClosure_cores_eq_top (by decide : 2 ≤ 4) ⟨q, hq⟩ hr hrs
    hRad hDisj' hRadius (fun i => hBelow i s le_rfl) hOff o k
  refine ⟨hNormal, fun w => ?_⟩
  have hw : w ∈ Subgroup.normalClosure (range (fun i => transportedLoop (k i)
      (fundamentalCircleLoop.map (T' i).core.continuous))) := hNormal.symm ▸ Subgroup.mem_top w
  simpa only [one_mul] using exists_relator_slide_sequence_of_mem_normalClosure hw 1

end

end Uniruledness.AbelianCover

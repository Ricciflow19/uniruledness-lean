import Uniruledness.AbelianCover.FramedCircleMorseExterior
import Uniruledness.AbelianCover.FramedCircleFamilyCoverFromGluing
import Uniruledness.AbelianCover.FramedCircleTubeFromCoordinates
import Uniruledness.AbelianCover.IndexTwoCommonLevelSurgery

/-! Use the actual lower Morse charts as the framed tubes in the
family surgery cover of the upper level. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev W := Euc 6
private abbrev V := Euc 5
private abbrev Q := sphere (0 : V) 1
private abbrev L := J (Fin 6 → ℝ)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {I M ι : Type} [Finite ι] [Nonempty ι] [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]

local instance indexTwoFamilyCoreDimension : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance indexTwoFamilyNormalDimension : Fact (Module.finrank ℝ V = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The actual upper Morse level carries the exact family surgery
cover associated with the actual lower framed tubes. -/
def HasIndexTwoMorseFamilyFramedCover (f : M → ℝ) (p : ι → M) (c : ℝ) (maxHalfWidth : ℝ := 1) : Prop :=
  ∃ (t : ℝ) (ht : 0 < t) (_ : t < maxHalfWidth) (A : RegularLevelAtlas (I := I) f (c - t) 6)
    (B : RegularLevelAtlas (I := I) f (c + t) 6),
    let X := {x // f x = c - t}
    let Y := {x // f x = c + t}
    letI := A.chartedSpace
    letI := B.chartedSpace
    letI := realLinearChartedSpace (M := X) levCoordinates
    letI := realLinearChartedSpace (M := Y) levCoordinates
    (PositiveJacobianAtlas (J (I → ℝ)) M →
      PositiveJacobianAtlas (J W) X ∧ PositiveJacobianAtlas (J W) Y) ∧
    ∃ (T : ι → FramedInteriorCircleTube (J W) X 5)
      (e₀ : ι → OpenPartialHomeomorph M (ℂ × V)),
      Pairwise (fun i j => Disjoint (T i).tube.target (T j).tube.target) ∧
      (∀ i, p i ∈ (e₀ i).source ∧ e₀ i (p i) = 0 ∧
        (∀ x ∈ (e₀ i).source, f x = c + quadraticMorseFunction (e₀ i x)) ∧
        (∀ z ∈ (T i).tube.source, ((T i).tube z).val =
          (e₀ i).symm (negativeQuadraticMorseLevel t ht z).val)) ∧
      ∃ (a b : ℝ), 0 < a ∧ a < b ∧ (∀ i, b < (T i).radius) ∧
        ∃ (ρ : ι → X → ℝ) (hρ : ∀ i, Continuous (ρ i)),
          (∀ i, (∀ p v, ‖v‖ ≤ b → ρ i ((T i).tube (p, v)) = ‖v‖) ∧
            (∀ u ≤ b, ρ i ⁻¹' Iio u = (T i).tube '' (univ ×ˢ ball (0 : V) u)) ∧
            EqOn (ρ i) (fun _ => b) (T i).tube.targetᶜ) ∧
          let U := circleFamilySurgeryExterior a hρ
          ∃ S : FramedCircleFamilySurgeryCover T a b U Y,
            ∀ i y, (S.cap i y).val = (e₀ i).symm (positiveQuadraticMorseLevel t ht y.val).val

set_option maxHeartbeats 21500000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Convert an actual common index-two level to the framed family
cover with standard Euclidean coordinates on the regular levels. -/
theorem HasIndexTwoCommonLevelSurgery.exists_framedFamilyCover
    [NormalSpace M] [SigmaCompactSpace M]
    {f : M → ℝ} {p : ι → M} {c maxHalfWidth : ℝ}
    (h : HasIndexTwoCommonLevelSurgery (I := I) f p c maxHalfWidth) :
    HasIndexTwoMorseFamilyFramedCover (I := I) f p c maxHalfWidth := by
  obtain ⟨t, ht, htMax, A, B, hPos, ρ₀, hρ₀, a, b, r, ha, hab, hbr, T, H, e₀, hDisj, _, hClosed,
    hPieces, e, hGraph, _, he, hei, G, hG⟩ := h
  let X := {x // f x = c - t}
  let Y := {x // f x = c + t}
  let := A.chartedSpace
  let := B.chartedSpace
  let := A.isManifold
  let := B.isManifold
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) levCoordinates
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) levCoordinates
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) levCoordinates
  have hTS (i : ι) := (hPieces i).2.2.2.1
  have hHS (i : ι) := (hPieces i).2.2.2.2.1
  have hT (i : ι) := (hPieces i).2.2.2.2.2.1
  have hTi (i : ι) := (hPieces i).2.2.2.2.2.2.1
  have hTE (i : ι) := (hPieces i).2.2.2.2.2.2.2.1
  have hHE (i : ι) := (hPieces i).2.2.2.2.2.2.2.2
  let F (i : ι) : FramedInteriorCircleTube (J W) X 5 :=
    FramedInteriorCircleTube.of_euclidean_openCoordinates (T i) (ha.trans (hab.trans hbr)) (hTS i)
      (DX.contMDiff.comp_contMDiffOn (hT i)) ((hTi i).comp DX.symm.contMDiff.contMDiffOn (fun _ hx => hx))
  have hFr (i : ι) : b < (F i).radius := hbr
  have hFd : Pairwise (fun i j => Disjoint (F i).tube.target (F j).tube.target) := hDisj
  choose ρ hρ hRadius hBelow hOff using fun i =>
    exists_framedTube_radial_cutoff_constant_outside (F i).tube (F i).tube_source (hFr i)
  let U := circleFamilySurgeryExterior a hρ
  let s := morseSurgeryRadius t a
  let U₀ : Opens X := ⟨{x | s < ρ₀ x.val}, isOpen_lt continuous_const (hρ₀.comp continuous_subtype_val)⟩
  have hClosed' : {x : X | ρ₀ x.val ≤ s} = ⋃ i : ι,
      (F i).tube '' (univ ×ˢ closedBall (0 : V) a) := hClosed
  have hUEq : U = U₀ :=
    circleFamilySurgeryExterior_eq_morseExterior F hab hρ (hρ₀.comp continuous_subtype_val)
      hRadius (fun i => hBelow i b le_rfl) s hClosed'
  let D₀ := diffeomorphRestrictOpens DX.symm U U₀ (fun x => by rw [hUEq]; rfl)
  let K := circleSurgeryCap 4 b
  let : ChartedSpace (ℂ × Euc 4) (ℂ × Q) := productSelfChartedSpace
  let : IsManifold (J (ℂ × Euc 4)) ω (ℂ × Q) := productSelf_isManifold
  let := circleSurgeryCapEuclideanChartedSpace 4 b
  let := circleSurgeryCap_isManifold 4 b
  let : ChartedSpace (Fin 6 → ℝ) K := realLinearChartedSpace (M := K) indexTwoSurgeryCapCoordinates
  let := realLinearChartedSpace_isManifold (M := K) (n := ∞) indexTwoSurgeryCapCoordinates
  let D₁ := (diffeomorphToRealLinearChartedSpace (M := K) (n := ∞)
    (circleSurgeryCapModelCoordinates 4)).symm.trans
      (diffeomorphToRealLinearChartedSpace (M := K) (n := ∞) indexTwoSurgeryCapCoordinates)
  let := sigmaManifoldChartedSpace (E := Fin 6 → ℝ) (X := fun _ : ι => K)
  let := sigmaManifold_isManifold (E := Fin 6 → ℝ) (X := fun _ : ι => K)
  let := openOverlapChartedSpace (E := Fin 6 → ℝ) e
  let := openOverlapGlue_isManifold e he hei
  have hAnn (x : U) (i : ι) (y : K) : D₀ x ∈ e.source ∧ e (D₀ x) = ⟨i, D₁ y⟩ ↔
      FramedCircleAnnulusRel (F i) a b x.val y.val := hGraph (D₀ x) i y
  obtain ⟨S, _, hCapMap⟩ :=
    exists_framedCircleFamilySurgeryCover_of_openOverlapGlue e D₀ D₁ he hei (G.trans DY) hAnn
  have hCap (i : ι) (y : K) : (G (openOverlapGlueInr e ⟨i, y⟩)).val =
      (e₀ i).symm (positiveQuadraticMorseLevel t ht y.val).val := by
    rw [hG]
    exact hHE i y.val ((hHS i).symm ▸ ⟨mem_ball_zero_iff.mpr y.property, mem_univ _⟩)
  have hPos' (hO : PositiveJacobianAtlas (J (I → ℝ)) M) :
      PositiveJacobianAtlas (J W) X ∧ PositiveJacobianAtlas (J W) Y :=
    ⟨positiveJacobianAtlas_realLinearChartedSpace (hPos hO).1 levCoordinates,
      positiveJacobianAtlas_realLinearChartedSpace (hPos hO).2 levCoordinates⟩
  refine ⟨t, ht, htMax, A, B, hPos', F, e₀, hFd, fun i => ⟨(hPieces i).1, (hPieces i).2.1,
    (hPieces i).2.2.1, hTE i⟩, a, b, ha, hab, hFr, ρ, hρ,
    fun i => ⟨hRadius i, hBelow i, hOff i⟩, S, ?_⟩
  intro i y
  rw [hCapMap]
  exact hCap i y

end

end Uniruledness.AbelianCover

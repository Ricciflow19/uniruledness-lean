import Uniruledness.AbelianCover.BoundarylessInteriorMorse
import Uniruledness.AbelianCover.BoundarylessInteriorOpenMaps
import Uniruledness.AbelianCover.RegularLevelProductCollar
import Uniruledness.AbelianCover.RoundMorseBandPresentation

/-! Read a Morse presentation from a compact manifold with boundary
whose middle band lies in the interior, with prescribed cross-sections
near its ends. -/

namespace Uniruledness.AbelianCover

open Function Matrix Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Coord (d : ℕ) := Fin d → ℝ
private abbrev Model (d : ℕ) := 𝓘(ℝ, Coord d)
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A product chart on an open neighborhood of a complete height
level. -/
structure HeightProductCollar
    {E F H K W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace W] [TopologicalSpace P] [ChartedSpace H W] [ChartedSpace K P]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (height : W → ℝ) (a : ℝ) where
  region : Opens W
  interval : Opens ℝ
  level_mem : a ∈ interval
  identify : (P × interval) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ region
  height_eq : ∀ p : P × interval, height (identify p).1 = p.2.1
  covers_level : ∀ w, height w = a → w ∈ region

section Interior

variable {E F H K W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace W] [TopologicalSpace P] [ChartedSpace H W] [ChartedSpace K P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [IsManifold I ∞ W]
  {f : W → ℝ} {a : ℝ}

/-- Transfer a collar contained in the interior to its boundaryless
coordinates. -/
def HeightProductCollar.toInterior (C : HeightProductCollar I J (P := P) f a)
    (h : (C.region : Set W) ⊆ I.interior W) :
    letI := boundarylessInteriorChartedSpace I (M := W)
    HeightProductCollar 𝓘(ℝ, E) J (P := P) (f ∘ Subtype.val : manifoldInteriorOpen I (M := W) → ℝ) a := by
  let := boundarylessInteriorChartedSpace I (M := W)
  exact
    { region := opensInBoundarylessInterior I C.region
      interval := C.interval
      level_mem := C.level_mem
      identify := C.identify.trans (boundarylessInterior_openSubsetDiffeomorph I C.region h)
      height_eq := C.height_eq
      covers_level := fun x hx => C.covers_level x.1 hx }

end Interior

variable {H W P : Type} {d : ℕ} [TopologicalSpace H] [SecondCountableTopology H]
  [TopologicalSpace W] [ChartedSpace H W] [CompactSpace W] [T2Space W]
  [TopologicalSpace P] [ChartedSpace (Coord d) P] [IsManifold (Model d) ∞ P]
  (I : ModelWithCorners ℝ (Coord (d + 1)) H) [IsManifold I ∞ W]

set_option maxHeartbeats 7600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A compact relative Morse band with collars of the sphere and the
target gives the boundaryless presentation used for PSC propagation.
The Hessian condition can be read directly in the original extended
charts. -/
theorem exists_roundMorseBandPresentation_of_compact_bordism
    (f : W → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a < b)
    (hInside : f ⁻¹' Icc l u ⊆ I.interior W)
    (hDistinct : InjOn f {p | f p ∈ Icc l u ∧ mfderiv I 𝓘(ℝ, ℝ) f p = 0})
    (hHessian : ∀ p, f p ∈ Icc l u → mfderiv I 𝓘(ℝ, ℝ) f p = 0 →
      let k := fun z => f ((extChartAt I p).symm (z + extChartAt I p p))
      let Q := morseTaylorMatrix k 0
      IsUnit (morseHessianMatrix k 0).det ∧
        ∃ hQ : Q.IsSymm,
          0 < Fintype.card {i // morseNegativeEigenvalue Q hQ i} ∧
          3 ≤ Fintype.card {i // ¬ morseNegativeEigenvalue Q hQ i})
    [Fact (Module.finrank ℝ (Euc (d + 1)) = d + 1)]
    (C : HeightProductCollar I (𝓡 d) (P := sphere (0 : Euc (d + 1)) 1) f a)
    (C' : HeightProductCollar I (Model d) (P := P) f b)
    (hC : (C.region : Set W) ⊆ I.interior W) (hC' : (C'.region : Set W) ⊆ I.interior W) :
    Nonempty (RoundMorseBandPresentation d P) := by
  let X := manifoldInteriorOpen I (M := W)
  let := boundarylessInteriorChartedSpace I (M := W)
  let := boundarylessInterior_isManifold I (M := W)
  let : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact H W
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Coord (d + 1)) X
  let f' : X → ℝ := f ∘ Subtype.val
  have hf' : ContMDiff (Model (d + 1)) 𝓘(ℝ, ℝ) ∞ f' :=
    hf.comp (boundarylessInterior_contMDiff_inclusion I)
  let A := C.toInterior hC
  let B := C'.toInterior hC'
  have hRegA (x : X) (hx : f' x = a) : mfderiv (Model (d + 1)) 𝓘(ℝ, ℝ) f' x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf' A.region A.interval A.identify A.height_eq
      ⟨x, A.covers_level x hx⟩
  have hRegB (x : X) (hx : f' x = b) : mfderiv (Model (d + 1)) 𝓘(ℝ, ℝ) f' x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf' B.region B.interval B.identify B.height_eq
      ⟨x, B.covers_level x hx⟩
  obtain ⟨AL⟩ := exists_regularLevelAtlas f' a d (Fintype.card_fin _) hf' hRegA
  obtain ⟨BL⟩ := exists_regularLevelAtlas f' b d (Fintype.card_fin _) hf' hRegB
  let := AL.chartedSpace
  let := BL.chartedSpace
  refine ⟨{
    ambient := X
    height := f'
    smoothHeight := hf'
    l := l
    u := u
    a := a
    b := b
    lower_inside := ha
    upper_inside := hb
    increasing := hab
    compactBand := ?_
    distinctCriticalValues := ?_
    admissibleHessian := ?_
    regularLower := hRegA
    regularUpper := hRegB
    atlasLower := AL
    atlasUpper := BL
    roundLower := (AL.productCollarDiffeomorph A.region A.interval A.level_mem A.identify
      A.height_eq A.covers_level).symm
    identifyUpper := BL.productCollarDiffeomorph B.region B.interval B.level_mem B.identify
      B.height_eq B.covers_level }⟩
  · have hK : IsCompact (f ⁻¹' Icc l u) := (isClosed_Icc.preimage hf.continuous).isCompact
    exact isCompact_preimage_manifoldInterior I hK hInside
  · intro x hx y hy hxy
    have hx' := (boundarylessInterior_height_mfderiv I f hf x).symm.trans hx.2
    have hy' := (boundarylessInterior_height_mfderiv I f hf y).symm.trans hy.2
    exact Subtype.ext (hDistinct ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ hxy)
  · intro x hx hCritical
    have hc := (boundarylessInterior_height_mfderiv I f hf x).symm.trans hCritical
    have h := hHessian x.1 hx hc
    obtain ⟨hMatrix, hTaylor⟩ := boundarylessInterior_height_hessians I f x
    unfold HasAdmissiblePSCMorseHessian
    dsimp only
    rwa [hMatrix, hTaylor]

end

end Uniruledness.AbelianCover

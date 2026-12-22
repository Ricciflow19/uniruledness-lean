import Uniruledness.AbelianCover.GluedMorseHeightBands
import Uniruledness.AbelianCover.SmoothOpenChartVectorField
import Uniruledness.AbelianCover.OpenOverlapSigmaCompact

/-! A prescribed ambient collar transition determines the
two open piece charts of a smooth height splice. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M N : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]

set_option maxHeartbeats 17000000 in
omit [DecidableEq I] in
/-- The two ambient open piece charts of a height splice have the
specified original transition on their entire common collar. -/
theorem exists_heightSplice_of_ambient_transition
    (f : M → ℝ) (g : N → ℝ)
    (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {l a u : ℝ} (ha : a ∈ Ioo l u) (x₀ : {x // f x = a})
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
    (hei : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target)
    (hES : e.source = f ⁻¹' Ioo l u) (hET : e.target = g ⁻¹' Ioo l u)
    (hEqu : ∀ x ∈ e.source, g (e x) = f x) :
    ∃ (W : Type) (tW : TopologicalSpace W),
      letI := tW
      ∃ cW : ChartedSpace (I → ℝ) W,
        letI := cW
        ∃ mW : IsManifold (J (I → ℝ)) ∞ W,
          letI := mW
          T2Space W ∧ SigmaCompactSpace W ∧
          ∃ (F : W → ℝ) (P : OpenPartialHomeomorph M W) (Q : OpenPartialHomeomorph N W),
            ContMDiff (J (I → ℝ)) R ∞ F ∧
            ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P P.source ∧
            ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P.symm P.target ∧
            ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ Q Q.source ∧
            ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ Q.symm Q.target ∧
            P.source = f ⁻¹' Iio u ∧ P.target = F ⁻¹' Iio u ∧
            Q.source = g ⁻¹' Ioi l ∧ Q.target = F ⁻¹' Ioi l ∧
            (∀ x ∈ P.source, F (P x) = f x) ∧ (∀ y ∈ Q.source, F (Q y) = g y) ∧
            (∀ x ∈ e.source, P x = Q (e x)) ∧
            {z | mfderiv (J (I → ℝ)) R F z = 0} =
              P '' {x | x ∈ P.source ∧ mfderiv (J (I → ℝ)) R f x = 0} ∪
              Q '' {y | y ∈ Q.source ∧ mfderiv (J (I → ℝ)) R g y = 0} ∧
            ∀ lo hi, IsCompact (f ⁻¹' Icc lo (min hi a)) → IsCompact (g ⁻¹' Icc (max lo a) hi) →
              IsCompact (F ⁻¹' Icc lo hi) := by
  let U := heightBandLowerOpen f hf.continuous u
  let V := heightBandUpperOpen g hg.continuous l
  have hX₀ : x₀.val ∈ e.source := hES.symm ▸ (show f x₀.val ∈ Ioo l u from x₀.property.symm ▸ ha)
  let xU : U := ⟨x₀.val, x₀.property.trans_lt ha.2⟩
  let yV : V := ⟨e x₀.val, ha.1.trans_eq ((hEqu x₀.val hX₀).trans x₀.property).symm⟩
  let L := opensInclusion_partialDiffeomorph (I := J (I → ℝ)) U ⟨xU⟩
  let R₀ := opensInclusion_partialDiffeomorph (I := J (I → ℝ)) V ⟨yV⟩
  let E : PartialDiffeomorph (J (I → ℝ)) (J (I → ℝ)) M N ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }
  let T := (L.trans E).trans R₀.symm
  let e' := T.toOpenPartialHomeomorph
  have hLT : L.target = (U : Set M) := Opens.openPartialHomeomorphSubtypeCoe_target U _
  have hRT : R₀.target = (V : Set N) := Opens.openPartialHomeomorphSubtypeCoe_target V _
  have hSrc : e'.source = {x | l < f x.val} := by
    ext x
    change ((x ∈ univ ∧ x.val ∈ e.source) ∧ e x.val ∈ R₀.target) ↔ l < f x.val
    rw [hRT]
    constructor
    · intro hx
      have h : x.val ∈ f ⁻¹' Ioo l u := hES ▸ hx.1.2
      exact h.1
    · intro hx
      have hxS : x.val ∈ e.source := hES.symm ▸ (show f x.val ∈ Ioo l u from ⟨hx, x.property⟩)
      have h : e x.val ∈ g ⁻¹' Ioo l u := hET ▸ e.map_source hxS
      exact ⟨⟨mem_univ _, hxS⟩, h.1⟩
  have hTgt : e'.target = {y | g y.val < u} := by
    ext y
    change (y ∈ univ ∧ (y.val ∈ e.target ∧ e.symm y.val ∈ L.target)) ↔ g y.val < u
    rw [hLT]
    constructor
    · intro hy
      have h : y.val ∈ g ⁻¹' Ioo l u := hET ▸ hy.2.1
      exact h.2
    · intro hy
      have hyT : y.val ∈ e.target := hET.symm ▸ (show g y.val ∈ Ioo l u from ⟨y.property, hy⟩)
      have h : e.symm y.val ∈ f ⁻¹' Ioo l u := hES ▸ e.map_target hyT
      exact ⟨mem_univ _, hyT, h.2⟩
  have hMap (x : U) (hx : x ∈ e'.source) : (e' x).val = e x.val := by
    change ((x ∈ univ ∧ x.val ∈ e.source) ∧ e x.val ∈ R₀.target) at hx
    exact R₀.right_inv hx.2
  have hEq (x : U) (hx : x ∈ e'.source) : g (e' x).val = f x.val := by
    rw [hMap x hx]
    have hx' : x ∈ {x | l < f x.val} := hSrc ▸ hx
    have hf' : x.val ∈ f ⁻¹' Ioo l u := ⟨hx', x.property⟩
    exact hEqu x.val (hES.symm ▸ hf')
  obtain ⟨hHaus, F, hF, hLeft, hRight, hCrit, hComp⟩ :=
    exists_gluedHeight_of_heightPreservingOpenOverlap f g hf hg ha e'
      T.contMDiffOn_toFun T.contMDiffOn_invFun hSrc hTgt hEq
  let W := OpenOverlapGlue e'
  let tW : TopologicalSpace W := inferInstance
  let cW := openOverlapChartedSpace (E := I → ℝ) e'
  let := cW
  let mW := openOverlapGlue_isManifold e' T.contMDiffOn_toFun T.contMDiffOn_invFun
  let := mW
  let : SigmaCompactSpace U := sigmaCompactSpace_manifold_open (H := I → ℝ) U
  let : SigmaCompactSpace V := sigmaCompactSpace_manifold_open (H := I → ℝ) V
  obtain ⟨hi, hj⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e' T.contMDiffOn_toFun T.contMDiffOn_invFun
  obtain ⟨P, hPS, hPT, hP, hPi, hPM⟩ := exists_ambient_partialDiffeomorph_of_open_piece U xU
    (openOverlapGlueInl e') hi (openOverlapGlueInl_isOpenEmbedding e').injective
  obtain ⟨Q, hQS, hQT, hQ, hQi, hQM⟩ := exists_ambient_partialDiffeomorph_of_open_piece V yV
    (openOverlapGlueInr e') hj (openOverlapGlueInr_isOpenEmbedding e').injective
  have hPL : P.target = F ⁻¹' Iio u := by
    rw [hPT]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change F (openOverlapGlueInl e' x) < u
      rw [hLeft]
      exact x.property
    · intro hz
      rcases openOverlapGlue_cover e' z with hzL | ⟨y, rfl⟩
      · exact hzL
      · have hyR : y ∈ {y | g y.val < u} := by
          change F (openOverlapGlueInr e' y) < u at hz
          rwa [hRight] at hz
        have hy : y ∈ e'.target := hTgt.symm ▸ hyR
        exact ⟨e'.symm y, (openOverlapGlueInl_eq_inr_iff e' _ _).mpr ⟨e'.map_target hy, e'.right_inv hy⟩⟩
  have hQR : Q.target = F ⁻¹' Ioi l := by
    rw [hQT]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      change l < F (openOverlapGlueInr e' y)
      rw [hRight]
      exact y.property
    · intro hz
      rcases openOverlapGlue_cover e' z with ⟨x, rfl⟩ | hzR
      · have hxL : x ∈ {x | l < f x.val} := by
          change l < F (openOverlapGlueInl e' x) at hz
          rwa [hLeft] at hz
        have hx : x ∈ e'.source := hSrc.symm ▸ hxL
        exact ⟨e' x, ((openOverlapGlueInl_eq_inr_iff e' _ _).mpr ⟨hx, rfl⟩).symm⟩
      · exact hzR
  refine ⟨W, tW, cW, mW, hHaus, openOverlapGlue_sigmaCompact e', F, P, Q, hF,
    hP, hPi, hQ, hQi, hPS, hPL, hQS, hQR, ?_, ?_, ?_, hCrit.trans ?_, hComp⟩
  · intro x hx
    have hxU : x ∈ (U : Set M) := hPS ▸ hx
    let x' : U := ⟨x, hxU⟩
    exact (congrArg F (hPM x')).trans (hLeft x')
  · intro y hy
    have hyV : y ∈ (V : Set N) := hQS ▸ hy
    let y' : V := ⟨y, hyV⟩
    exact (congrArg F (hQM y')).trans (hRight y')
  · intro x hx
    have hxC : x ∈ f ⁻¹' Ioo l u := hES ▸ hx
    let x' : U := ⟨x, hxC.2⟩
    have hxL : x' ∈ {x | l < f x.val} := hxC.1
    have hS : x' ∈ e'.source := hSrc.symm ▸ hxL
    have hRight' : Q (e x) = openOverlapGlueInr e' (e' x') := (hMap x' hS) ▸ hQM (e' x')
    exact (hPM x').trans
      (((openOverlapGlueInl_eq_inr_iff e' x' (e' x')).mpr ⟨hS, rfl⟩).trans hRight'.symm)
  · congr 1
    · ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨hPS.symm ▸ x.property, hx⟩, hPM x⟩
      · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
        have hxU : x ∈ (U : Set M) := hPS ▸ hx
        let x' : U := ⟨x, hxU⟩
        exact ⟨x', hc, (hPM x').symm⟩
    · ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.val, ⟨hQS.symm ▸ y.property, hy⟩, hQM y⟩
      · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
        have hyV : y ∈ (V : Set N) := hQS ▸ hy
        let y' : V := ⟨y, hyV⟩
        exact ⟨y', hc, (hQM y').symm⟩

end

end Uniruledness.AbelianCover

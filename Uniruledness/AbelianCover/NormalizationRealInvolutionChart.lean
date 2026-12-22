import Uniruledness.AbelianCover.AntilinearInvolutionFixedSpace
import Uniruledness.AbelianCover.NormalizationRealFixedLocus
import Uniruledness.AbelianCover.NormedLocalDiffeomorph

/-!
# Smooth reflection coordinates around the real fixed locus
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev U := Fin 3 → ℝ
private abbrev τ := normalizationComplexConjugation

/-- A symmetric neighborhood of a fixed point in one of the ordinary
complex charts, written in its affine coordinates. -/
def NormalizationComplexAnalyticChart.involutionDomain (A : NormalizationComplexAnalyticChart) : Set V :=
  A.chart.target ∩ A.chart.symm ⁻¹' (A.chart.source ∩ normalizationComplexConjugation ⁻¹' A.chart.source)

private theorem NormalizationComplexAnalyticChart.involutionDomain_isOpen (A : NormalizationComplexAnalyticChart) :
    IsOpen A.involutionDomain :=
  A.chart.symm.isOpen_inter_preimage (A.chart.open_source.inter
    (A.chart.open_source.preimage normalizationComplexConjugation_continuous))

private def NormalizationComplexAnalyticChart.involutionCoordinates (A : NormalizationComplexAnalyticChart) (v : V) : V :=
  A.chart (τ (A.chart.symm v))

private theorem NormalizationComplexAnalyticChart.involutionDomain_stable
    (A : NormalizationComplexAnalyticChart) (v : V) (hv : v ∈ A.involutionDomain) :
    A.involutionCoordinates v ∈ A.involutionDomain := by
  have hv' : τ (A.chart.symm v) ∈ A.chart.source := hv.2.2
  have hMap := A.chart.map_source hv'
  have hInv := A.chart.left_inv hv'
  refine ⟨hMap, ⟨?_, ?_⟩⟩
  · change A.chart.symm (A.chart (τ (A.chart.symm v))) ∈ A.chart.source
    rwa [hInv]
  · change normalizationComplexConjugation (A.chart.symm (A.chart (τ (A.chart.symm v)))) ∈ A.chart.source
    rw [hInv]
    change normalizationComplexConjugation (normalizationComplexConjugation (A.chart.symm v)) ∈ A.chart.source
    rw [normalizationComplexConjugation_involutive]
    exact hv.2.1

private theorem NormalizationComplexAnalyticChart.involutionCoordinates_involutive
    (A : NormalizationComplexAnalyticChart) (v : V) (hv : v ∈ A.involutionDomain) :
    A.involutionCoordinates (A.involutionCoordinates v) = v := by
  have hInv := A.chart.left_inv hv.2.2
  change A.chart (τ (A.chart.symm (A.chart (τ (A.chart.symm v))))) = v
  rw [hInv]
  change A.chart (normalizationComplexConjugation (normalizationComplexConjugation (A.chart.symm v))) = v
  rw [normalizationComplexConjugation_involutive, A.chart.right_inv hv.1]

private theorem NormalizationComplexAnalyticChart.involutionCoordinates_analyticAt
    (A : NormalizationComplexAnalyticChart) (v : V) (hv : v ∈ A.involutionDomain) :
    AnalyticAt ℝ A.involutionCoordinates v :=
  A.conjugation_real_analyticAt A v hv.1 hv.2.2

/-- An actual chart with smooth reflection coordinates, whose fixed locus
is the zero section of the imaginary real three-space. -/
structure NormalizationRealInvolutionChart (q : Z) where
  base : NormalizationComplexAnalyticChart
  coordinates : OpenPartialHomeomorph V (U × U)
  base_mem : q ∈ base.chart.source
  center_mem : base.chart q ∈ coordinates.source
  center_zero : coordinates (base.chart q) = 0
  source_subset : coordinates.source ⊆ base.involutionDomain
  smooth : ContDiffOn ℝ ∞ coordinates coordinates.source
  inverseSmooth : ContDiffOn ℝ ∞ coordinates.symm coordinates.target
  reflection : ∀ v ∈ coordinates.source,
    base.involutionCoordinates v ∈ coordinates.source ∧
      coordinates (base.involutionCoordinates v) = ((coordinates v).1, -(coordinates v).2)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
/-- The fixed-point linearization of the antiholomorphic involution
uses averaging with its derivative and the ordinary inverse function theorem. -/
theorem normalizationRealPoint_exists_complex_involutionChart (q : Z) (hq : q ∈ normalizationRealPoints) :
    ∃ C : NormalizationRealInvolutionChart q, ∀ v ∈ C.coordinates.source, ∀ u : V,
      fderiv ℝ C.coordinates v (Complex.I • u) =
        (-(fderiv ℝ C.coordinates v u).2, (fderiv ℝ C.coordinates v u).1) := by
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  have hA : q ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  let z := A.chart q
  let f := A.involutionCoordinates
  let W := A.involutionDomain
  have hW : IsOpen W := A.involutionDomain_isOpen
  have hZ : z ∈ W := by
    refine ⟨A.chart.map_source hA, ?_⟩
    change A.chart.symm (A.chart q) ∈ A.chart.source ∩ normalizationComplexConjugation ⁻¹' A.chart.source
    rw [A.chart.left_inv hA]
    refine ⟨hA, ?_⟩
    change normalizationComplexConjugation q ∈ A.chart.source
    have hFix : normalizationComplexConjugation q = q := hq
    rwa [hFix]
  have hFz : f z = z := by
    change A.chart (τ (A.chart.symm (A.chart q))) = A.chart q
    rw [A.chart.left_inv hA]
    exact congrArg A.chart hq
  let D := fderiv ℝ f z
  have hDD : D.comp D = ContinuousLinearMap.id ℝ V := by
    have h := A.conjugation_fderiv_inverse A z hZ.1 hZ.2.2
    change (fderiv ℝ f (f z)).comp (fderiv ℝ f z) = _ at h
    rw [hFz] at h
    exact h
  have hDInv (v : V) : D (D v) = v := congrFun (congrArg DFunLike.coe hDD) v
  have hAnti (r : ℂ) (v : V) : D (r • v) = starRingEnd ℂ r • D v :=
    A.conjugation_fderiv_smul A z hZ.1 hZ.2.2 r v
  obtain ⟨L, hL, hLI⟩ := conjugateLinearInvolution_exists_complex_split_coordinates D hDInv hAnti
  let G (v : V) := (2 : ℝ)⁻¹ • ((v - z) + D (f v - z))
  have hGz : G z = 0 := by simp [G, hFz]
  have hGNear : ∀ᶠ v in 𝓝 z, ContDiffAt ℝ ∞ G v := by
    filter_upwards [hW.eventually_mem hZ] with v hv
    have hf := (A.involutionCoordinates_analyticAt v hv).contDiffAt (n := ∞)
    change ContDiffAt ℝ ∞ (fun v => (2 : ℝ)⁻¹ • ((v - z) + D (f v - z))) v
    exact ((contDiffAt_id.sub contDiffAt_const).add (D.contDiff.contDiffAt.comp v (hf.sub contDiffAt_const))).const_smul _
  have hDer : HasFDerivAt G (ContinuousLinearMap.id ℝ V) z := by
    have hf : HasFDerivAt f D z := (A.involutionCoordinates_analyticAt z hZ).differentiableAt.hasFDerivAt
    have h := (((hasFDerivAt_id z).sub (hasFDerivAt_const (c := z) z)).add
      (D.hasFDerivAt.comp z (hf.sub (hasFDerivAt_const (c := z) z)))).const_smul ((2 : ℝ)⁻¹)
    convert h using 1
    · rfl
    · rw [sub_zero, sub_zero, hDD, ← two_smul ℝ (ContinuousLinearMap.id ℝ V), smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  obtain ⟨e, he, hEq, hSmooth, hInverse⟩ := exists_normed_openLocalDiffeomorph G z (ContinuousLinearEquiv.refl ℝ V) hGNear hDer
  have hfOn : ContinuousOn f W := fun v hv => (A.involutionCoordinates_analyticAt v hv).continuousAt.continuousWithinAt
  let S := W ∩ f ⁻¹' e.source
  have hS : IsOpen S := hfOn.isOpen_inter_preimage hW e.open_source
  let e' := e.restrOpen S hS
  have hz' : z ∈ e'.source := ⟨he, hZ, by simpa [hFz] using he⟩
  have hMap (v : V) (hv : v ∈ e'.source) : f v ∈ e'.source := by
    have hV : v ∈ W := hv.2.1
    refine ⟨hv.2.2, A.involutionDomain_stable v hV, ?_⟩
    change f (f v) ∈ e.source
    have hInv : f (f v) = v := A.involutionCoordinates_involutive v hV
    rw [hInv]
    exact hv.1
  have hG (v : V) (hv : v ∈ W) : G (f v) = D (G v) := by
    change (2 : ℝ)⁻¹ • ((f v - z) + D (f (f v) - z)) =
      D ((2 : ℝ)⁻¹ • ((v - z) + D (f v - z)))
    have hInv : f (f v) = v := A.involutionCoordinates_involutive v hv
    rw [hInv, map_smul, map_add, hDInv, add_comm]
  let E := e'.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hEsource : E.source = e'.source := by simp [E]
  have hE (v : V) : E v = L (G v) := by
    change L (e v) = L (G v)
    rw [show e v = G v from congrFun hEq v]
  refine ⟨⟨A, E, hA, hEsource.symm ▸ hz', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change E z = 0
    rw [hE, hGz, map_zero]
  · rw [hEsource]
    exact fun _ hv => hv.2.1
  · rw [hEsource]
    change ContDiffOn ℝ ∞ (fun v => L (e v)) e'.source
    exact L.contDiff.comp_contDiffOn (hSmooth.mono fun _ hv => hv.1)
  · intro y hy
    have hY : L.symm y ∈ e'.target := by
      change y ∈ (e'.trans L.toHomeomorph.toOpenPartialHomeomorph).target at hy
      rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy.2
    have hY' : L.symm y ∈ e.target := hY.1
    have hInv := (hInverse.contDiffAt (e.open_target.mem_nhds hY')).comp y L.symm.contDiff.contDiffAt
    exact hInv.contDiffWithinAt
  · intro v hv
    have hv' : v ∈ e'.source := hEsource ▸ hv
    refine ⟨hEsource.symm ▸ hMap v hv', ?_⟩
    change E (f v) = ((E v).1, -(E v).2)
    rw [hE, hG v hv'.2.1, hL, hE]
  · intro v hv u
    have hvW : v ∈ W := (hEsource ▸ hv).2.1
    let Dv := fderiv ℝ f v
    let DG := (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ V + D.comp Dv)
    have hf : HasFDerivAt f Dv v :=
      (A.involutionCoordinates_analyticAt v hvW).differentiableAt.hasFDerivAt
    have hDerG : HasFDerivAt G DG v := by
      have h := (((hasFDerivAt_id v).sub (hasFDerivAt_const (c := z) v)).add
        (D.hasFDerivAt.comp v (hf.sub (hasFDerivAt_const (c := z) v)))).const_smul ((2 : ℝ)⁻¹)
      convert h using 1
      · rfl
      · rw [sub_zero, sub_zero]
    have hDerE : HasFDerivAt E (L.toContinuousLinearMap.comp DG) v := by
      have h := L.hasFDerivAt.comp v hDerG
      exact h.congr_of_eventuallyEq (Eventually.of_forall hE)
    have hAntiV (r : ℂ) (w : V) : Dv (r • w) = starRingEnd ℂ r • Dv w :=
      A.conjugation_fderiv_smul A v hvW.1 hvW.2.2 r w
    have hDG (w : V) : DG (Complex.I • w) = Complex.I • DG w := by
      have hD2 : D (Dv (Complex.I • w)) = Complex.I • D (Dv w) := by
        rw [hAntiV, hAnti, Complex.conj_I, map_neg, Complex.conj_I, neg_neg]
      change (2 : ℝ)⁻¹ • (Complex.I • w + D (Dv (Complex.I • w))) =
        Complex.I • ((2 : ℝ)⁻¹ • (w + D (Dv w)))
      rw [hD2, ← smul_add, smul_comm ((2 : ℝ)⁻¹) Complex.I]
    rw [hDerE.fderiv]
    change L (DG (Complex.I • u)) = (-(L (DG u)).2, (L (DG u)).1)
    rw [hDG, hLI]

/-- Smooth reflection charts exist at all points of the actual real
fixed set, with the original local-coordinate interface. -/
theorem normalizationRealPoint_exists_involutionChart (q : Z) (hq : q ∈ normalizationRealPoints) :
    Nonempty (NormalizationRealInvolutionChart q) := by
  obtain ⟨C, _⟩ := normalizationRealPoint_exists_complex_involutionChart q hq
  exact ⟨C⟩

/-- The smooth neighborhood of the fixed point in split real coordinates. -/
def NormalizationRealInvolutionChart.ambientChart {q : Z} (C : NormalizationRealInvolutionChart q) :
    OpenPartialHomeomorph Z (U × U) := C.base.chart.trans C.coordinates

theorem NormalizationRealInvolutionChart.ambientChart_center_mem {q : Z} (C : NormalizationRealInvolutionChart q) :
    q ∈ C.ambientChart.source := ⟨C.base_mem, C.center_mem⟩

/-- The full conjugation action, including transverse directions, is the
ordinary linear reflection in this chart. -/
theorem NormalizationRealInvolutionChart.ambientChart_reflection {q r : Z}
    (C : NormalizationRealInvolutionChart q) (hr : r ∈ C.ambientChart.source) :
    normalizationComplexConjugation r ∈ C.ambientChart.source ∧
      C.ambientChart (normalizationComplexConjugation r) = ((C.ambientChart r).1, -(C.ambientChart r).2) := by
  have hW := C.source_subset hr.2
  have hInv := C.base.chart.left_inv hr.1
  have hR := C.reflection (C.base.chart r) hr.2
  have hDom : τ r ∈ C.base.chart.source := by
    have h := hW.2.2
    change normalizationComplexConjugation (C.base.chart.symm (C.base.chart r)) ∈ C.base.chart.source at h
    rwa [hInv] at h
  change C.base.involutionCoordinates (C.base.chart r) ∈ C.coordinates.source ∧
    C.coordinates (C.base.involutionCoordinates (C.base.chart r)) = _ at hR
  have hF : C.base.involutionCoordinates (C.base.chart r) = C.base.chart (τ r) := by
    change C.base.chart (τ (C.base.chart.symm (C.base.chart r))) = _
    rw [hInv]
  rw [hF] at hR
  exact ⟨⟨hDom, hR.1⟩, hR.2⟩

/-- The actual real points in a reflection chart are exactly its zero
imaginary-coordinate section. -/
theorem NormalizationRealInvolutionChart.ambientChart_real_iff {q r : Z}
    (C : NormalizationRealInvolutionChart q) (hr : r ∈ C.ambientChart.source) :
    r ∈ normalizationRealPoints ↔ (C.ambientChart r).2 = 0 := by
  have h := C.ambientChart_reflection hr
  constructor
  · intro hFix
    change normalizationComplexConjugation r = r at hFix
    rw [hFix] at h
    have hY : (C.ambientChart r).2 = -(C.ambientChart r).2 := congrArg Prod.snd h.2
    funext i
    have hi := congrFun hY i
    change (C.ambientChart r).2 i = -((C.ambientChart r).2 i) at hi
    change (C.ambientChart r).2 i = 0
    linarith
  · intro hZero
    change normalizationComplexConjugation r = r
    apply C.ambientChart.injOn h.1 hr
    rw [h.2, hZero, neg_zero]
    exact Prod.ext rfl hZero.symm

/-- The changes between reflection charts are smooth on their ordinary
ambient overlap domains. -/
theorem NormalizationRealInvolutionChart.ambientChart_transition_smoothAt {q r : Z}
    (C : NormalizationRealInvolutionChart q) (D : NormalizationRealInvolutionChart r)
    (v : U × U) (hv : v ∈ (C.ambientChart.symm.trans D.ambientChart).source) :
    ContDiffAt ℝ ∞ (fun w => D.ambientChart (C.ambientChart.symm w)) v := by
  let E := C.ambientChart
  let F := D.ambientChart
  have hV : v ∈ E.target := hv.1
  have hR : E.symm v ∈ F.source := hv.2
  have hC : v ∈ C.coordinates.target := hV.1
  have hx : C.coordinates.symm v ∈ C.base.chart.target := hV.2
  have hD : C.base.chart.symm (C.coordinates.symm v) ∈ D.base.chart.source := hR.1
  have hY : D.base.chart (C.base.chart.symm (C.coordinates.symm v)) ∈ D.coordinates.source := hR.2
  have h1 := C.inverseSmooth.contDiffAt (C.coordinates.open_target.mem_nhds hC)
  have h2 : ContDiffAt ℝ ∞ (fun w => D.base.chart (C.base.chart.symm w)) (C.coordinates.symm v) :=
    ((C.base.transition_analyticAt D.base _ hx hD).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h3 := D.smooth.contDiffAt (D.coordinates.open_source.mem_nhds hY)
  change ContDiffAt ℝ ∞ (fun w => D.coordinates (D.base.chart (C.base.chart.symm (C.coordinates.symm w)))) v
  exact h3.comp v (h2.comp v h1)


private def splitComplexRotation (x : U × U) : U × U := (-x.2, x.1)

private theorem reflection_inverseDerivative_complex {q : Z} (C : NormalizationRealInvolutionChart q)
    (hComplex : ∀ v ∈ C.coordinates.source, ∀ u : V,
      fderiv ℝ C.coordinates v (Complex.I • u) = splitComplexRotation (fderiv ℝ C.coordinates v u))
    (w : U × U) (hw : w ∈ C.coordinates.target) (u : U × U) :
    fderiv ℝ C.coordinates.symm w (splitComplexRotation u) =
      Complex.I • fderiv ℝ C.coordinates.symm w u := by
  let e := C.coordinates
  let v := e.symm w
  have hv : v ∈ e.source := e.map_target hw
  let A := fderiv ℝ e v
  let B := fderiv ℝ e.symm w
  have hA : HasFDerivAt e A v := ((C.smooth.contDiffAt (e.open_source.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt e.symm B w := ((C.inverseSmooth.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hBack : e v = w := e.right_inv hw
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (U × U) := by
    have h := hA.comp w hB
    have hNear : (fun z => e (e.symm z)) =ᶠ[𝓝 w] id := by
      filter_upwards [e.open_target.eventually_mem hw] with z hz
      exact e.right_inv hz
    exact (h.congr_of_eventuallyEq hNear.symm).unique (hasFDerivAt_id w)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ V := by
    have hB' : HasFDerivAt e.symm B (e v) := hBack.symm ▸ hB
    have h := hB'.comp v hA
    have hNear : (fun z => e.symm (e z)) =ᶠ[𝓝 v] id := by
      filter_upwards [e.open_source.eventually_mem hv] with z hz
      exact e.left_inv hz
    exact (h.congr_of_eventuallyEq hNear.symm).unique (hasFDerivAt_id v)
  have hInj : Function.Injective A := by
    intro x y he
    have hx : B (A x) = x := DFunLike.congr_fun hBA x
    have hy : B (A y) = y := DFunLike.congr_fun hBA y
    exact hx.symm.trans ((congrArg B he).trans hy)
  have hRight (w' : U × U) : A (B w') = w' := DFunLike.congr_fun hAB w'
  apply hInj
  change A (B (splitComplexRotation u)) = A (Complex.I • B u)
  rw [hRight, show A (Complex.I • B u) = splitComplexRotation (A (B u)) from hComplex v hv (B u), hRight]

set_option maxHeartbeats 14000000 in
/-- The derivative between complex-compatible reflection charts commutes
with the complex structure in their split real coordinate models. -/
theorem NormalizationRealInvolutionChart.ambientTransition_complexDerivative {q r : Z}
    (C : NormalizationRealInvolutionChart q) (D : NormalizationRealInvolutionChart r)
    (hC : ∀ v ∈ C.coordinates.source, ∀ u : V,
      fderiv ℝ C.coordinates v (Complex.I • u) = (-(fderiv ℝ C.coordinates v u).2, (fderiv ℝ C.coordinates v u).1))
    (hD : ∀ v ∈ D.coordinates.source, ∀ u : V,
      fderiv ℝ D.coordinates v (Complex.I • u) = (-(fderiv ℝ D.coordinates v u).2, (fderiv ℝ D.coordinates v u).1))
    (w : U × U) (hw : w ∈ (C.ambientChart.symm.trans D.ambientChart).source) (u : U × U) :
    fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) w (-u.2, u.1) =
      (-(fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) w u).2,
        (fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) w u).1) := by
  let a := C.coordinates.symm w
  let T (z : V) := D.base.chart (C.base.chart.symm z)
  let b := T a
  have hV : w ∈ C.coordinates.target := hw.1.1
  have ha : a ∈ C.base.chart.target := hw.1.2
  have hBase : C.base.chart.symm a ∈ D.base.chart.source := hw.2.1
  have hb : b ∈ D.coordinates.source := hw.2.2
  let A := fderiv ℝ C.coordinates.symm w
  let B := fderiv ℝ T a
  let E := fderiv ℝ D.coordinates b
  have hA : HasFDerivAt C.coordinates.symm A w :=
    ((C.inverseSmooth.contDiffAt (C.coordinates.open_target.mem_nhds hV)).differentiableAt (by simp)).hasFDerivAt
  have hBcomplex : HasFDerivAt T (fderiv ℂ T a) a :=
    (C.base.transition_analyticAt D.base _ ha hBase).differentiableAt.hasFDerivAt
  have hB : HasFDerivAt T B a := by
    change HasFDerivAt T (fderiv ℝ T a) a
    rw [(hBcomplex.restrictScalars ℝ).fderiv]
    exact hBcomplex.restrictScalars ℝ
  have hE : HasFDerivAt D.coordinates E b :=
    ((D.smooth.contDiffAt (D.coordinates.open_source.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  have hChain := hE.comp w (hB.comp w hA)
  have hDer : fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) w = E.comp (B.comp A) := hChain.fderiv
  have hAComplex : A (splitComplexRotation u) = Complex.I • A u :=
    reflection_inverseDerivative_complex C hC w hV u
  have hBComplex (v : V) : B (Complex.I • v) = Complex.I • B v := by
    have he : B = (fderiv ℂ T a).restrictScalars ℝ := (hBcomplex.restrictScalars ℝ).fderiv
    rw [he]
    exact map_smul (fderiv ℂ T a) Complex.I v
  have hEComplex (v : V) : E (Complex.I • v) = splitComplexRotation (E v) := hD b hb v
  rw [hDer]
  change E (B (A (splitComplexRotation u))) = splitComplexRotation (E (B (A u)))
  rw [hAComplex, hBComplex, hEComplex]

set_option maxHeartbeats 14000000 in
/-- At a real point, the normal derivative of a complex-compatible
reflection-chart transition is identical to its real tangential
derivative under multiplication by the complex unit. -/
theorem NormalizationRealInvolutionChart.ambientTransition_normalDerivative {q r : Z}
    (C : NormalizationRealInvolutionChart q) (D : NormalizationRealInvolutionChart r)
    (hC : ∀ v ∈ C.coordinates.source, ∀ u : V,
      fderiv ℝ C.coordinates v (Complex.I • u) = (-(fderiv ℝ C.coordinates v u).2, (fderiv ℝ C.coordinates v u).1))
    (hD : ∀ v ∈ D.coordinates.source, ∀ u : V,
      fderiv ℝ D.coordinates v (Complex.I • u) = (-(fderiv ℝ D.coordinates v u).2, (fderiv ℝ D.coordinates v u).1))
    (x : U) (hx : (x, (0 : U)) ∈ (C.ambientChart.symm.trans D.ambientChart).source) (u : U) :
    fderiv ℝ (fun z => D.ambientChart (C.ambientChart.symm z)) (x, 0) (0, u) =
      (0, fderiv ℝ (fun y : U => (D.ambientChart (C.ambientChart.symm (y, 0))).1) x u) := by
  let G (z : U × U) := D.ambientChart (C.ambientChart.symm z)
  let A := fderiv ℝ G (x, (0 : U))
  let h (y : U) := (G (y, 0)).1
  let B := fderiv ℝ h x
  have hA : HasFDerivAt G A (x, (0 : U)) :=
    ((C.ambientChart_transition_smoothAt D (x, 0) hx).differentiableAt (by simp)).hasFDerivAt
  have hIncl : HasFDerivAt (fun y : U => (y, (0 : U))) (ContinuousLinearMap.inl ℝ U U) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (c := (0 : U)) x)
  have hReal := hA.comp x hIncl
  have hFirst : HasFDerivAt h ((ContinuousLinearMap.fst ℝ U U).comp (A.comp (ContinuousLinearMap.inl ℝ U U))) x :=
    (ContinuousLinearMap.fst ℝ U U).hasFDerivAt.comp x hReal
  have hFirstEq : (A (u, 0)).1 = B u := (DFunLike.congr_fun hFirst.fderiv u).symm
  have hNear : (fun y : U => (G (y, 0)).2) =ᶠ[𝓝 x] fun _ => (0 : U) := by
    have hCont : Continuous (fun y : U => (y, (0 : U))) := continuous_id.prodMk continuous_const
    filter_upwards [hCont.continuousAt.eventually ((C.ambientChart.symm.trans D.ambientChart).open_source.eventually_mem hx)]
      with y hy
    have hTarget : (y, (0 : U)) ∈ C.ambientChart.target := hy.1
    have hp : C.ambientChart.symm (y, (0 : U)) ∈ normalizationRealPoints := by
      apply (C.ambientChart_real_iff (C.ambientChart.map_target hTarget)).mpr
      rw [C.ambientChart.right_inv hTarget]
    exact (D.ambientChart_real_iff hy.2).mp hp
  have hSecond := (ContinuousLinearMap.snd ℝ U U).hasFDerivAt.comp x hReal
  have hSecond' := hSecond.congr_of_eventuallyEq hNear.symm
  have hSecondEq : (A (u, 0)).2 = 0 :=
    DFunLike.congr_fun (hSecond'.unique (hasFDerivAt_const (c := (0 : U)) x)) u
  have hNormal := C.ambientTransition_complexDerivative D hC hD (x, 0) hx (u, 0)
  change A (- (0 : U), u) = (-(A (u, 0)).2, (A (u, 0)).1) at hNormal
  rw [neg_zero, hFirstEq, hSecondEq, neg_zero] at hNormal
  exact hNormal

end

end Uniruledness.AbelianCover

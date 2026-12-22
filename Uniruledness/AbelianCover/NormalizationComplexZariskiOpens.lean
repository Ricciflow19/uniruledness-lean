import Uniruledness.AbelianCover.AffineFieldPoints
import Uniruledness.AbelianCover.NormalizationComplexAffineRegularCharts

/-!
# Algebraic opens in the ordinary complex topology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance complexZariskiBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance complexZariskiBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev K := Spec (CommRingCat.of ℂ)

/-- The scheme support of an ordinary complex point of the normalization. -/
def normalizationComplexPointSupport (q : normalizationComplexPoints) : Z :=
  (normalizationComplexPointEquiv.symm q).val (IsLocalRing.closedPoint ℂ)

set_option backward.isDefEq.respectTransparency false in
private theorem affineEvaluationPrime_continuousOn (R : CommRingCat)
    (ev : V → R →+* ℂ) (U : Set V) (h : ∀ r : R, ContinuousOn (fun v => ev v r) U) :
    ContinuousOn (fun v => (affineFieldPoint (ev v) : PrimeSpectrum R)) U := by
  rw [continuousOn_iff_continuous_domRestrict, PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨r, rfl⟩
  have hEq : (fun v : U => (affineFieldPoint (ev v.val) : PrimeSpectrum R)) ⁻¹'
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) =
      (fun v : U => ev v.val r) ⁻¹' {0}ᶜ := by
    ext v
    exact affineFieldPoint_mem_basicOpen (ev v.val) r
  change IsOpen ((fun v : U => (affineFieldPoint (ev v.val) : PrimeSpectrum R)) ⁻¹'
    (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)))
  rw [hEq]
  exact isOpen_compl_singleton.preimage ((continuousOn_iff_continuous_domRestrict.mp (h r)))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Passing from ordinary complex points to scheme supports is continuous. -/
theorem normalizationComplexPointSupport_continuous : Continuous normalizationComplexPointSupport := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨A, R, j, ev, hq, _, hEval, hHol⟩ := normalizationComplexPoint_has_affineRegularChart q
  have hPrime := affineEvaluationPrime_continuousOn R ev A.chart.target fun r v hv =>
    (hHol v hv r).continuousAt.continuousWithinAt
  have hOn : ContinuousOn (fun v => j (affineFieldPoint (ev v))) A.chart.target :=
    j.continuous.comp_continuousOn hPrime
  have hComp := hOn.comp A.chart.continuousOn (fun v hv => A.chart.map_source hv)
  apply (hComp.congr ?_).continuousAt (A.chart.open_source.mem_nhds hq)
  intro v hv
  have hPoint := hEval (A.chart v) (A.chart.map_source hv)
  rw [A.chart.left_inv hv] at hPoint
  have hAt := congrArg (fun x : K ⟶ Z => x (IsLocalRing.closedPoint ℂ)) hPoint
  change normalizationComplexPointSupport v = j (Spec.map (CommRingCat.ofHom (ev (A.chart v)))
    (IsLocalRing.closedPoint ℂ)) at hAt
  have hClosed : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [hClosed] at hAt
  exact hAt

/-- The inverse image of a Zariski open is open in the complex topology. -/
theorem normalizationComplexPointSupport_isOpen_preimage (U : Z.Opens) :
    IsOpen (normalizationComplexPointSupport ⁻¹' (U : Set Z)) :=
  U.isOpen.preimage normalizationComplexPointSupport_continuous

end

end Uniruledness.AbelianCover

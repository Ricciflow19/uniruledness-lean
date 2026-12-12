import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Uniruledness.AbelianCover.CanonicalCubeCurvaturePairing
import Uniruledness.AbelianCover.PositiveHermitianDeterminant

/-!
# Chart scalar densities from positive Hermitian metrics
-/

namespace Uniruledness.AbelianCover

open Filter Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

set_option maxHeartbeats 400000 in
/-- The real Ricci trace in a unitary frame supplies a solution of the
pointwise Kähler scalar wedge identity. -/
theorem exists_kahlerMetricCoordinateScalarWedge [Nonempty I]
    (k : ℕ) (hDim : Fintype.card I = k + 1) (H : V → Mat) (form : V → TwoForm) (x : V)
    (hH : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z)
    (hPos : ∀ᶠ z in 𝓝 x, (H z).PosDef)
    (hClosed : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ form z ∧ extDeriv form z = 0)
    (hForm : ∀ᶠ z in 𝓝 x, ∀ i j : I, ∀ a b : ℂ,
      form z ![Pi.single i a, Pi.single j b] = (star a * H z i j * b).im) :
    ∃ S : ℝ,
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) •
        extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x)
        (coordinateTwoFormPower (form x) k) = (S / 2) • coordinateTwoFormPower (form x) (k + 1) := by
  have h := kahlerMetricCoordinateDeterminant_scalarWedge_identity k hDim H form x hH hPos hClosed hForm
  let hp := hPos.self_of_nhds
  letI : NormedAddCommGroup V := (H x).toNormedAddCommGroup hp
  letI : SeminormedAddCommGroup V := (H x).toSeminormedAddCommGroup hp.posSemidef
  letI : InnerProductSpace ℂ V := (H x).toInnerProductSpace hp.posSemidef
  have hBasis : Nonempty (OrthonormalBasis I ℂ V) :=
    ⟨(stdOrthonormalBasis ℂ V).reindex (Fintype.equivFinOfCardEq
      (show Fintype.card I = Module.finrank ℂ V by simp)).symm⟩
  obtain ⟨b⟩ := hBasis
  exact ⟨_, h b⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (I → ℂ) M] [IsManifold (𝓘(ℝ, I → ℂ)) ∞ M]
  {μ : Measure (I → ℂ)} [IsAddHaarMeasure μ]

/-- Smooth positive Hermitian metric data with closed associated forms give
coordinate scalar densities whose atlas integral is the canonical-cube pairing. -/
theorem compactKahlerMetric_exists_scalarIntegral_eq_canonicalCubeCurvaturePairing [Nonempty I]
    (k : ℕ) (hDim : Fintype.card I = k + 1) (b : Module.Basis (Fin (2 * k + 2)) ℝ V)
    (H : M → V → Mat) (q : M → V → ℝ) (η : M → V → TwoForm)
    (hH : ∀ i : M, ContDiffOn ℝ 2 (H i) (chartAt V i).target)
    (hq : ∀ i : M, ContDiffOn ℝ 2 (q i) (chartAt V i).target)
    (hHPos : ∀ i : M, ∀ y ∈ (chartAt V i).target, (H i y).PosDef)
    (hqPos : ∀ i : M, ∀ y ∈ (chartAt V i).target, 0 < q i y)
    (hChange : ∀ i j : M, ∀ x ∈ (chartAt V i).source, x ∈ (chartAt V j).source →
      ∃ P : Mat, P.det ≠ 0 ∧
        H i (chartAt V i x) = Pᴴ * H j (chartAt V j x) * P ∧
        q i (chartAt V i x) = q j (chartAt V j x) * Complex.normSq ((P.det⁻¹) ^ 3))
    (hSmooth : ∀ i : M, ContDiffOn ℝ ∞ (η i) (chartAt V i).target)
    (hClosed : ∀ i : M, ∀ x ∈ (chartAt V i).target, extDeriv (η i) x = 0)
    (hAssoc : ∀ i : M, ∀ x ∈ (chartAt V i).target, ∀ j l : I, ∀ a d : ℂ,
      η i x ![Pi.single j a, Pi.single l d] = (star a * H i x j l * d).im)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      ContDiffAt ℂ 2 ((chartAt V i).symm.trans (chartAt V j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ)) :
    ∃ S : M → V → ℝ,
      (∀ i x, x ∈ (chartAt V i).target →
        (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
          (coordinateTwoFormPower (η i x) k) =
          (S i x / 2) • coordinateTwoFormPower (η i x) (k + 1)) ∧
      ∃ t : Finset M, ∃ p : t → M → ℝ,
        (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
        (∀ i : t, tsupport (p i) ⊆ (chartAt V (i : M)).source) ∧
        (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt V (i : M)).symm x))
          (chartAt V (i : M)).target) ∧
        (∑ i : t, ∫ x in (chartAt V (i : M)).target, p i ((chartAt V (i : M)).symm x) *
          ((S i x / 2) * coordinateTwoFormPower (η i x) (k + 1) b / ((k + 1).factorial : ℝ)) ∂μ) =
          (1 / (6 * (k.factorial : ℝ))) *
            ∑ i : t, ∫ x in (chartAt V (i : M)).target, p i ((chartAt V (i : M)).symm x) *
              coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
                (coordinateTwoFormPower (η i x) k) b ∂μ := by
  classical
  let c (i : M) := chartAt V i
  have hDet (i : M) : ContDiffOn ℝ 2 (fun x => (H i x).det.re) (c i).target := by
    refine (c i).open_target.contDiffOn_iff.mpr fun x hx => matrixDet_re_contDiffAt ?_
    exact fun j l => matrixEntry_contDiffAt j l ((hH i).contDiffAt ((c i).open_target.mem_nhds hx))
  have hPoint (i : M) (x : V) : ∃ s : ℝ, x ∈ (c i).target →
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
        (coordinateTwoFormPower (η i x) k) = (s / 2) • coordinateTwoFormPower (η i x) (k + 1) := by
    by_cases hx : x ∈ (c i).target
    · have hNear := (c i).open_target.eventually_mem hx
      obtain ⟨s, hs⟩ := exists_kahlerMetricCoordinateScalarWedge k hDim (H i) (η i) x
        (hNear.mono (fun _ hy => (hH i).contDiffAt ((c i).open_target.mem_nhds hy)))
        (hNear.mono (fun _ hy => hHPos i _ hy))
        (hNear.mono (fun y hy => ⟨((hSmooth i).contDiffAt ((c i).open_target.mem_nhds hy)).differentiableAt
          (by simp), hClosed i y hy⟩))
        (hNear.mono (fun _ hy => hAssoc i _ hy))
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose S hS using hPoint
  refine ⟨S, hS, ?_⟩
  exact compactHolomorphicChartedSpace_scalarIntegral_eq_canonicalCubeCurvaturePairing (μ := μ)
    k b H q S η hDet hq (fun i y hy => positiveHermitianDeterminant_re_pos (hHPos i y hy)) hqPos
    hChange hSmooth hClosed hTrans hForm hS

end

end Uniruledness.AbelianCover

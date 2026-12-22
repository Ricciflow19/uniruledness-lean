import Uniruledness.AbelianCover.SurgeryBaseCollarGlue
import Uniruledness.AbelianCover.SurgeryBaseStraightening
import Uniruledness.AbelianCover.CoordinateGeodesicStraightening

/-! Uniform round inner cylinders in a finite cover of the surgery tube. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := I ⊕ J
private abbrev Collar (I J : Type*) := PUnit.{1} ⊕ Slice I J
private abbrev MetricField (I : Type*) := V I → Matrix I I ℝ
private abbrev round (I : Type*) [Fintype I] [DecidableEq I] : MetricField I :=
  conformalCoordinateMetric roundStereographicScale

set_option maxHeartbeats 2100000 in
/-- A uniform upper bound on the thin normal radius ensures that the
base deformation can be spliced into every chart at the same cut. It
retains each outer geodesic germ and gives the same two round factors
at the inner end of every collar. -/
theorem coordinateSurgery_family_exists_roundCylinder_extension {Λ : Type*} [Finite Λ]
    (b₀ : Λ → MetricField J) (K : Λ → Set (V (Slice I J))) (hK : ∀ l, IsCompact (K l))
    (hI : 1 < Fintype.card I) (hb₀Symm : ∀ l y i j, b₀ l y i j = b₀ l y j i)
    (hb₀PD : ∀ l z, z ∈ K l → (b₀ l (secondCoordinateProjection z)).PosDef)
    (hb₀ : ∀ l z, z ∈ K l → ∀ i j, ContDiffAt ℝ ∞ (fun y => b₀ l y i j) (secondCoordinateProjection z))
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ R > 0, ∀ (ρ S T₀ : ℝ), 0 < ρ → ρ < R → 0 < S → 0 < T₀ →
      ∀ H₀ : Λ → MetricField (Collar I J),
        (∀ l z, z ∈ K l → ∀ s < 2 * S, positiveSmoothCoordinateMetricAt (H₀ l) (collarCoordinatePoint s z)) →
        (∀ l z, z ∈ K l → ∀ s < -T₀, H₀ l =ᶠ[𝓝 (collarCoordinatePoint s z)]
          collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • round I x) (b₀ l))) →
        ρ ^ 2 < c₀ ∧ ∃ T₁ τ, 0 < T₁ ∧ ContDiff ℝ ∞ τ ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
          (∀ t ≤ 0, τ t = 0) ∧ (∀ t ≥ T₁, τ t = 1) ∧
          ∀ l z, z ∈ K l →
            let B (t : ℝ) := productCoordinateMetric (fun x => ρ ^ 2 • round I x)
              (fun y => (1 - τ t) • b₀ l y + τ t • round J y)
            let H := coordinateSurgeryCollarWithBase (H₀ l) B T₀
            (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s z)) ∧
            (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s z)] H₀ l) ∧
            ∀ s < -(T₀ + 2 + T₁), H =ᶠ[𝓝 (collarCoordinatePoint s z)]
              collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • round I x) (round J)) := by
  let K₁ (l : Λ) := firstCoordinateProjection (I := I) (J := J) '' K l
  let K₂ (l : Λ) := secondCoordinateProjection (I := I) (J := J) '' K l
  have hK₁ (l : Λ) : IsCompact (K₁ l) := (hK l).image (firstCoordinateProjection (I := I) (J := J)).continuous
  have hK₂ (l : Λ) : IsCompact (K₂ l) := (hK l).image (secondCoordinateProjection (I := I) (J := J)).continuous
  have hAPos (x : V I) : positiveSmoothCoordinateMetricAt (round I) x :=
    ⟨Matrix.PosDef.one.smul (roundStereographicScale_pos x), roundStereographicMetric_smoothAt x,
      roundStereographicScalarCurvature_pos x hI⟩
  have haSymm (x : V I) (i j : I) : round I x i j = round I x j i := by
    simp [round, conformalCoordinateMetric, Matrix.one_apply, eq_comm]
  have hb₁Symm (x : V J) (i j : J) : round J x i j = round J x j i := by
    simp [round, conformalCoordinateMetric, Matrix.one_apply, eq_comm]
  have hbP (l : Λ) (y : V J) (hy : y ∈ K₂ l) : (b₀ l y).PosDef := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact hb₀PD l z hz
  have hbS (l : Λ) (y : V J) (hy : y ∈ K₂ l) (i j : J) : ContDiffAt ℝ ∞ (fun x => b₀ l x i j) y := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact hb₀ l z hz i j
  have hNear := coordinateSurgery_family_eventually_exists_base_straightening
    (fun _ => round I) b₀ (fun _ => round J) K₁ K₂ hK₁ hK₂
    (fun _ x _ => hAPos x) (fun _ => haSymm) hb₀Symm (fun _ => hb₁Symm) hbP
    (fun _ y _ => Matrix.PosDef.one.smul (roundStereographicScale_pos y)) hbS
    (fun _ y _ => roundStereographicMetric_smoothAt y)
  have hSq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun ρ : ℝ => ρ ^ 2) := continuous_id.pow 2
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.continuousAt.tendsto (x := (0 : ℝ))
  have hSmall : ∀ᶠ ρ in 𝓝 0, ρ ^ 2 < c₀ :=
    hSq.eventually (isOpen_Iio.eventually_mem (show (0 : ℝ) ∈ Iio c₀ from hc₀))
  obtain ⟨R, hR, hClose⟩ := Metric.eventually_nhds_iff.mp (hSmall.and (hSq.eventually hNear))
  refine ⟨R, hR, ?_⟩
  intro ρ S T₀ hρ hρR hS hT₀ H₀ hH₀ hInner₀
  have hDist : dist ρ 0 < R := by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ] using hρR
  obtain ⟨hScale, hClose'⟩ := hClose hDist
  obtain ⟨T₁, τ, hT₁, hτ, hRange, hτ₀, hτ₁, hPSC⟩ := hClose' (sq_pos_of_pos hρ)
  refine ⟨hScale, T₁, τ, hT₁, hτ, hRange, hτ₀, hτ₁, ?_⟩
  intro l z hz
  let B (t : ℝ) := productCoordinateMetric (fun x => ρ ^ 2 • round I x)
    (fun y => (1 - τ t) • b₀ l y + τ t • round J y)
  let P₀ := productCoordinateMetric (fun x => ρ ^ 2 • round I x) (b₀ l)
  let P₁ := productCoordinateMetric (fun x => ρ ^ 2 • round I x) (round J)
  have hSymm (t : ℝ) (q : V (Slice I J)) (i j : Slice I J) : B t q i j = B t q j i := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [B, productCoordinateMetric, haSymm, hb₀Symm, hb₁Symm]
  have hB₀ (t : ℝ) (ht : t ≤ 0) : B t = P₀ := by
    simp only [B, P₀, hτ₀ t ht, sub_zero, one_smul, zero_smul, add_zero]
  have hB₁ (t : ℝ) (ht : T₁ ≤ t) : B t = P₁ := by
    simp only [B, P₁, hτ₁ t ht, sub_self, zero_smul, one_smul, zero_add]
  exact coordinateSurgeryCollarWithBase_positive (H₀ l) B P₀ P₁ z T₀ T₁ S hT₀ hT₁ hS
    (hH₀ l z hz) (hInner₀ l z hz) (fun s => hPSC l s z ⟨z, hz, rfl⟩ ⟨z, hz, rfl⟩) hSymm hB₀ hB₁

end

end Uniruledness.AbelianCover

import Mathlib.Geometry.Manifold.Riemannian.Basic
import Uniruledness.AbelianCover.FermatPowerManifold

/-!
# A smooth flat metric on every finite Fermat power
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped Bundle ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → E
private abbrev J (m : ℕ) := Fin m × Fin 2
private abbrev W (m : ℕ) := EuclideanSpace ℝ (J m)
private abbrev I (m : ℕ) := 𝓘(ℝ, V m)

local instance (m : ℕ) : ChartedSpace (V m) (T m) := fermatPowerChartedSpace m
local instance (m : ℕ) : IsManifold (I m) ω (T m) := fermatPower_isManifold m ℝ

private abbrev FV (m : ℕ) := TangentSpace (M := T m) (I m)

private def fermatPowerEuclideanEquiv (m : ℕ) : V m ≃L[ℝ] W m :=
  (fermatPowerRealCoordinateEquiv m).symm.trans (EuclideanSpace.equiv (𝕜 := ℝ) (ι := J m)).symm

/-- The Euclidean scalar product read in the real coordinates of the
Fermat power. -/
def fermatPowerModelInner (m : ℕ) : V m →L[ℝ] V m →L[ℝ] ℝ :=
  let e := (fermatPowerEuclideanEquiv m).toContinuousLinearMap
  let g : W m →L[ℝ] W m →L[ℝ] ℝ := innerSL ℝ
  ((g.comp e).flip.comp e).flip

theorem fermatPowerModelInner_apply (m : ℕ) (v w : V m) :
    fermatPowerModelInner m v w = inner ℝ (fermatPowerEuclideanEquiv m v) (fermatPowerEuclideanEquiv m w) :=
  rfl

/-- The product metric has identity Gram matrix in the real affine
coordinate basis. -/
theorem fermatPowerModelInner_coordinate_basis (m : ℕ) (i j : J m) :
    fermatPowerModelInner m (fermatPowerRealCoordinateEquiv m (Pi.single i 1))
      (fermatPowerRealCoordinateEquiv m (Pi.single j 1)) = (1 : Matrix (J m) (J m) ℝ) i j := by
  have h (a : J m) : fermatPowerEuclideanEquiv m
      (fermatPowerRealCoordinateEquiv m (Pi.single a 1)) = EuclideanSpace.basisFun (J m) ℝ a := by
    change (EuclideanSpace.equiv (𝕜 := ℝ) (ι := J m)).symm ((fermatPowerRealCoordinateEquiv m).symm
      (fermatPowerRealCoordinateEquiv m (Pi.single a 1))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, EuclideanSpace.basisFun_apply] <;> rfl
  rw [fermatPowerModelInner_apply, h i, h j, Matrix.one_apply]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (J m) ℝ).orthonormal) i j

set_option backward.isDefEq.respectTransparency false in
theorem fermatPowerTangentTrivialization_symm {m : ℕ} (x y : T m)
    (hy : y ∈ (chartAt (V m) x).source) (v : V m) :
    (trivializationAt (V m) (FV m) x).symm y v = v := by
  have hb : y ∈ (trivializationAt (V m) (FV m) x).baseSet := hy
  refine (Bundle.Trivialization.symmL_apply (R := ℝ) (trivializationAt (V m) (FV m) x) hb v).symm.trans ?_
  rw [TangentBundle.symmL_trivializationAt_eq_core hb]
  change tangentCoordChange (I m) x y y v = v
  rw [fermatPowerTangentCoordChange_eq_id x y y hy (mem_chart_source (V m) y)]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- This is a smooth Riemannian metric in the native tangent bundle
of the actual product, for every number of Fermat factors. -/
def fermatPowerRiemannianMetric (m : ℕ) : ContMDiffRiemannianMetric (I m) ω (V m) (FV m) where
  inner _ := fermatPowerModelInner m
  symm _ v w := by
    change fermatPowerModelInner m (show V m from v) (show V m from w) =
      fermatPowerModelInner m (show V m from w) (show V m from v)
    simp only [fermatPowerModelInner_apply]
    exact real_inner_comm _ _
  pos _ v hv := by
    change 0 < fermatPowerModelInner m (show V m from v) (show V m from v)
    rw [fermatPowerModelInner_apply]
    apply real_inner_self_pos.mpr
    intro h
    apply hv
    exact (fermatPowerEuclideanEquiv m).injective (h.trans (map_zero _).symm)
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : V m | fermatPowerModelInner m v v < 1}
    have h := (riemannianMetricVectorSpace (W m)).isVonNBounded 0
    change Bornology.IsVonNBounded ℝ {w : W m | inner ℝ w w < 1} at h
    let e := fermatPowerEuclideanEquiv m
    apply (h.image e.symm.toContinuousLinearMap).subset
    intro v hv
    have hNorm : inner ℝ (e v) (e v) < 1 := by
      change fermatPowerModelInner m v v < 1 at hv
      simpa only [fermatPowerModelInner_apply] using hv
    exact ⟨e v, hNorm, e.symm_apply_apply v⟩
  contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    apply (contMDiffAt_const (c := fermatPowerModelInner m)).congr_of_eventuallyEq
    filter_upwards [(chartAt (V m) x).open_source.eventually_mem (mem_chart_source (V m) x)] with y hy
    rw [hom_trivializationAt_apply]
    ext v w
    have hb : y ∈ (trivializationAt (V m) (FV m) x).baseSet := hy
    have hTriv : y ∈ (trivializationAt ℝ (Bundle.Trivial (T m) ℝ) x).baseSet := by
      change y ∈ (univ : Set (T m))
      trivial
    rw [inCoordinates_apply_eq₂ hb hb hTriv]
    simp only [fermatPowerTangentTrivialization_symm x y hy, Bundle.Trivialization.linearMapAt_apply,
      ite_eq_left hTriv]
    rfl

end

end Uniruledness.AbelianCover

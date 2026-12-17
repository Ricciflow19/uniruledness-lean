import Uniruledness.AbelianCover.MorseSurgeryPSC
import Uniruledness.AbelianCover.RegularBandPSC

/-! Scalar-curvature propagation between regular levels, stated in the
intrinsic dimensions of a Morse chart. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {f : M → ℝ} {d : ℕ}

private abbrev Model (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Level (f : M → ℝ) (a : ℝ) := {x // f x = a}

/-- Existence of a smooth Riemannian metric with positive scalar
curvature on the regular level with its sliced atlas. -/
def RegularLevelAtlas.HasPositiveScalarCurvature {a : ℝ} (A : RegularLevelAtlas (I := I) f a d) : Prop :=
  letI := A.chartedSpace
  letI := A.isManifold
  ∃ G : ContMDiffRiemannianMetric (Model (Fin d → ℝ)) ∞ (Fin d → ℝ)
      (TangentSpace (M := Level f a) (Model (Fin d → ℝ))),
    ∀ x : Level f a, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Fin d → ℝ) x x)

/-- A level in a compact band is compact under its subspace topology. -/
theorem compactSpace_level_of_compact_band
    (hf : Continuous f) {l u a : ℝ} (ha : a ∈ Icc l u) (hK : IsCompact (f ⁻¹' Icc l u)) :
    CompactSpace (Level f a) := by
  have hClosed : IsClosed {x | f x = a} := isClosed_eq hf continuous_const
  have hSub : {x | f x = a} ⊆ f ⁻¹' Icc l u := by
    intro x hx
    change f x ∈ Icc l u
    change f x = a at hx
    rwa [hx]
  exact isCompact_iff_compactSpace.mp (hK.of_isClosed_subset hClosed hSub)

private def orthonormalCoefficientEquiv (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : (Fin (Module.finrank ℝ F) → ℝ) ≃L[ℝ] F :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ F) => ℝ)).symm.trans
    (stdOrthonormalBasis ℝ F).repr.symm.toContinuousLinearEquiv

private theorem orthonormalCoefficientEquiv_pair (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x y : Fin (Module.finrank ℝ F) → ℝ) :
    ⟪orthonormalCoefficientEquiv F x, orthonormalCoefficientEquiv F y⟫_ℝ = x ⬝ᵥ y := by
  change ⟪(stdOrthonormalBasis ℝ F).repr.symm (WithLp.toLp 2 x),
    (stdOrthonormalBasis ℝ F).repr.symm (WithLp.toLp 2 y)⟫_ℝ = x ⬝ᵥ y
  rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [Pi.star_apply, star_trivial, WithLp.ofLp_toLp] using dotProduct_comm y x

private def orthonormalPole (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (h : 0 < Module.finrank ℝ F) : sphere (0 : F) 1 :=
  ⟨stdOrthonormalBasis ℝ F ⟨0, h⟩, mem_sphere_zero_iff_norm.mpr
    ((stdOrthonormalBasis ℝ F).orthonormal.norm_eq_one ⟨0, h⟩)⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- Moving through a compact band of regular levels preserves positive
scalar curvature. -/
theorem RegularLevelAtlas.psc_of_regularBand (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature :=
  exists_compactRegularBand_positiveRiemannianMetric f hf ha hb hComp hRegular A B

set_option maxHeartbeats 6100000 in
/-- A Morse chart with nonzero descending dimension and ascending
dimension at least three preserves positive scalar curvature across
its critical value. It suffices that the squared chart radius
exceeds the distance from the critical value to the two levels. -/
theorem RegularLevelAtlas.psc_of_morseBand
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {c t l u r₀ : ℝ}
    (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d)
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hNeg : 0 < Module.finrank ℝ E) (hPos : 3 ≤ Module.finrank ℝ V)
    (hRank : Module.finrank ℝ E + Module.finrank ℝ V = d + 1)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (htRoom : t < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  let Rmax := (t + r₀ ^ 2) / 2
  let r₃ := Real.sqrt ((Rmax - t) / 4)
  have hRmax : t < Rmax := by dsimp [Rmax]; linarith
  have hOuter : Rmax < r₀ ^ 2 := by dsimp [Rmax]; linarith
  have hr₃ : 0 < r₃ := Real.sqrt_pos_of_pos (by linarith)
  have hRadius : morseSurgeryRadius t r₃ ≤ Rmax := by
    dsimp [morseSurgeryRadius, r₃]
    rw [Real.sq_sqrt (by linarith)]
    linarith
  let m := Module.finrank ℝ E - 1
  let n := Module.finrank ℝ V - 1
  let : Fact (Module.finrank ℝ E = m + 1) := ⟨by dsimp [m]; omega⟩
  let : Fact (Module.finrank ℝ V = n + 1) := ⟨by dsimp [n]; omega⟩
  have hn : 1 < n := by dsimp [n]; omega
  have hCoord : Fintype.card (Fin d) = Fintype.card (Fin (Module.finrank ℝ E) ⊕ Fin n) := by
    simp only [Fintype.card_fin, Fintype.card_sum, n]
    omega
  let σ := Fintype.equivOfCardEq hCoord
  let L := (LinearEquiv.piCongrLeft ℝ (fun _ : Fin (Module.finrank ℝ E) ⊕ Fin n => ℝ) σ).toContinuousLinearEquiv
  let : CompactSpace (Level f (c - t)) := compactSpace_level_of_compact_band hf.continuous (Ioo_subset_Icc_self ha) hComp
  rintro ⟨G, hG⟩
  exact exists_pscMetric_across_morseSurgery (m := m) (n := n) hf A B e he hei hHeight
    ha hb ht hr₀ hr₃ hRadius hOuter hChart hComp hRegular L
    (orthonormalCoefficientEquiv E) (orthonormalCoefficientEquiv_pair E)
    (orthonormalCoefficientEquiv V) (orthonormalCoefficientEquiv_pair V) hn
    (orthonormalPole E hNeg) (orthonormalPole V (by omega)) G hG

end

end Uniruledness.AbelianCover

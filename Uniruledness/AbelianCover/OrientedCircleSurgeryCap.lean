import Uniruledness.AbelianCover.EuclideanCircleSurgeryCapChart
import Uniruledness.AbelianCover.FramedSurgeryCapTopology
import Uniruledness.AbelianCover.OrientedEuclideanCapGluing

/-! A framed circle surgery gluing inherits an orientation from its
retained piece without changing any point of the glued manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]
  [IsManifold (J n) ∞ M]

local instance orientedCircleSurgeryCapCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance orientedCircleSurgeryCapNormalDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 13000000 in
/-- Rechart the cap to extend the orientation of the retained piece.
The identity between the two smooth gluings preserves the exterior
and the cap pointwise. -/
theorem exists_oriented_circleSurgery_glue_atlas
    (hn : 0 < n) (hM : PositiveJacobianAtlas (J n) M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (q : sphere (0 : Euc (n + 1)) 1)
    (e : OpenPartialHomeomorph M (circleSurgeryCap n b)) (hET : e.target = {y | a < ‖y.val.1‖}) :
    let K := circleSurgeryCap n b
    let cap₀ := circleSurgeryCapEuclideanChartedSpace n b
    letI := cap₀
    let chart₀ := openOverlapChartedSpace (E := Euc (n + 2)) e
    ∀ (_he : ContMDiffOn (J n) (J n) ∞ e e.source) (_hei : ContMDiffOn (J n) (J n) ∞ e.symm e.target),
      ∃ cap₁ : ChartedSpace (Euc (n + 2)) K,
        letI := cap₁
        let chart₁ := openOverlapChartedSpace (E := Euc (n + 2)) e
        letI := chart₁
        ∃ (_ : IsManifold (J n) ∞ K) (_ : IsManifold (J n) ∞ (OpenOverlapGlue e)),
          PositiveJacobianAtlas (J n) (OpenOverlapGlue e) ∧
          ∃ D : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (J n) (J n)
            (OpenOverlapGlue e) _ chart₀ (OpenOverlapGlue e) _ chart₁ ∞,
            ∀ z, D z = z := by
  intro K cap₀
  let := cap₀
  let cm₀ := circleSurgeryCap_isManifold n b
  let := cm₀
  intro chart₀ he hei
  have hRankC : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    exact_mod_cast (by decide : 1 < (2 : ℕ))
  have hRankV : 1 < Module.rank ℝ (Euc (n + 1)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n + 1 by omega)
  have hTarget : IsPathConnected e.target := hET.symm ▸
    framedSurgeryCap_overlap_isPathConnected hRankC hRankV (1 : Circle) ha hab
  have hConn : IsConnected e.source := by
    suffices h : IsPathConnected e.source from h.isConnected
    rw [isPathConnected_iff_pathConnectedSpace] at hTarget ⊢
    exact e.toHomeomorphSourceTarget.symm.pathConnectedSpace
  obtain ⟨C, hC⟩ := exists_circleSurgeryCap_global_euclidean_chart (ha.trans hab) q
  obtain ⟨T, hT, he', hei', hOrient⟩ :=
    exists_positive_euclidean_cap_gluing_atlas (show 1 < n + 2 by omega) hM C hC e hConn he hei
  obtain ⟨hTo, hFrom⟩ := fullSourceChartedSpace_contMDiff_id (J n) T hT
  let b₁ := T.toOpenPartialHomeomorph
  let cap₁ := fullSourceChartedSpace b₁ hT
  let cm₁ := fullSourceChartedSpace_isManifold (J n) b₁ hT
  let Dcap : @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (J n) (J n) K _ cap₀ K _ cap₁ ∞ :=
    @Diffeomorph.mk ℝ _ _ _ _ _ _ _ _ _ _ _ (J n) (J n) K _ cap₀ K _ cap₁ ∞
      (Equiv.refl K) hTo hFrom
  let Dext := Diffeomorph.refl (J n) M ∞
  obtain ⟨D, hLeft, hRight⟩ :=
    @exists_openOverlapGlue_diffeomorph_of_piece_diffeomorphs (Euc (n + 2)) M K
      _ _ _ _ _ cap₀ _ cm₀ M K _ _ _ cap₁ _ cm₁ e e he hei he' hei' Dext Dcap
      (fun _ => Iff.rfl) (fun x _ => show e x = e x from rfl)
  let := cap₁
  let := cm₁
  exact ⟨cap₁, cm₁, openOverlapGlue_isManifold e he' hei', hOrient, D, fun z => by
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hLeft x
    · exact hRight y⟩

end

end Uniruledness.AbelianCover

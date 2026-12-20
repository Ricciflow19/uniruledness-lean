import Uniruledness.AbelianCover.FramedCircleFamilyCoverAfterOneSurgery
import Uniruledness.AbelianCover.SequentialFramedCircleSurgeries

/-! An arbitrary member of a finite simultaneous framed surgery
can be performed first, with the remaining surgery data transferred
to the resulting compact smooth manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [TopologicalSpace Y] {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) Y]

/-- Data of the surviving framed family after the first surgery,
including the exact original exterior and all the cap markings. -/
def HasTransferredFramedFamilySurgery
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι) {a b : ℝ}
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc (n + 2)) W]
    (L : (⟨{x | a < ρ i x}, isOpen_lt continuous_const (hρ i)⟩ : Opens M) → W)
    (R : circleSurgeryCap n b → W) : Prop :=
  ∃ (B : {j : ι // j ≠ i} → FramedInteriorCircleTube (J n) (W) (n + 1))
    (σ : {j : ι // j ≠ i} → W → ℝ) (hσ : ∀ j, Continuous (σ j)),
    Pairwise (fun j k => Disjoint (B j).tube.target (B k).tube.target) ∧
    (∀ j, (B j).radius = (A j.val).radius) ∧
    (∀ j p v, ‖v‖ ≤ b → σ j ((B j).tube (p, v)) = ‖v‖) ∧
    (∀ j u, u ≤ b → σ j ⁻¹' Iio u = (B j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) ∧
    (∀ j, EqOn (σ j) (fun _ => b) (B j).tube.targetᶜ) ∧
    (∀ j z, z ∈ (A j.val).tube.source → ∃ x : (⟨{x | a < ρ i x}, isOpen_lt continuous_const (hρ i)⟩ : Opens M),
      x.val = (A j.val).tube z ∧ (B j).tube z = L x) ∧
    (∀ j x, σ j (L x) = ρ j.val x.val) ∧
    (∀ j y, σ j (R y) = b) ∧
    ∃ T : FramedCircleFamilySurgeryCover B a b (circleFamilySurgeryExterior a hσ) Y,
      (∀ (x : circleFamilySurgeryExterior a hρ) (z : circleFamilySurgeryExterior a hσ),
        z.val = L ⟨x.val, x.property i⟩ → T.exterior z = S.exterior x) ∧
      (∀ y (z : circleFamilySurgeryExterior a hσ), z.val = R y → T.exterior z = S.cap i y) ∧
      ∀ j y, T.cap j y = S.cap j.val y

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 550000 in
/-- Perform the selected circle surgery first, keep the full coordinates
of every surviving frame, and regard the original final manifold as
surgery on the transferred family with the same remaining cap maps. -/
theorem exists_first_step_of_framed_circle_family_surgery
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    (hDisj : Pairwise (fun j k => Disjoint (A j).tube.target (A k).tube.target))
    (q₀ : Sphere n) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    (hRadius : ∀ j p v, ‖v‖ ≤ b → ρ j ((A j).tube (p, v)) = ‖v‖)
    (hBelow : ∀ j u, u ≤ b → ρ j ⁻¹' Iio u = (A j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u))
    (hOff : ∀ j, EqOn (ρ j) (fun _ => b) (A j).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y) :
    let U₀ : Opens M := ⟨{x | a < ρ i x}, isOpen_lt continuous_const (hρ i)⟩
    let K := circleSurgeryCap n b
    letI := circleSurgeryCapEuclideanChartedSpace n b
    ∃ (e : OpenPartialHomeomorph U₀ K) (he : ContMDiffOn (J n) (J n) ∞ e e.source)
      (hei : ContMDiffOn (J n) (J n) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := Euc (n + 2)) e
      CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      e.source = {x | ρ i x.val < b} ∧ e.target = {y | a < ‖y.val.1‖} ∧
      (∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel (A i) a b x.val y.val) ∧
      HasTransferredFramedFamilySurgery A i ρ hρ S (openOverlapGlueInl e) (openOverlapGlueInr e) := by
  intro U₀ K
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  obtain ⟨e, hES, hET, hSwap, _, hPolar, he, hei, hC, hT2, hL⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff (A i) q₀ ha hab (hRad i)
      (ρ i) (hρ i) (hRadius i) (hBelow i b le_rfl)
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  let := openOverlapGlue_isManifold e he hei
  let := hC
  let := hT2
  have hGraph := framedCircleSurgery_overlap_iff_annulusRel (A i) ha (hRad i) (ρ i) (hρ i)
    (hRadius i) e hES hSwap hPolar
  have hA (x : M) (hx : ρ i x < b) : x ∈ (A i).tube.target := by
    obtain ⟨z, hz, rfl⟩ := hBelow i b le_rfl ▸ (show x ∈ ρ i ⁻¹' Iio b from hx)
    exact (A i).tube.map_source ((A i).tube_source.symm ▸ ⟨hz.1, ball_subset_ball (hRad i).le hz.2⟩)
  have hKeep (j : {j : ι // j ≠ i}) : (A j.val).tube.target ⊆ U₀ := by
    intro x hx
    exact hab.trans_le (le_of_not_gt fun h => disjoint_left.mp (hDisj (Ne.symm j.property)) (hA x h) hx)
  have hMiss (j : {j : ι // j ≠ i}) (x : U₀) (hx : x ∈ e.source) : x.val ∉ (A j.val).tube.target :=
    fun h => disjoint_left.mp (hDisj (Ne.symm j.property)) (hA x.val (show x ∈ {x | ρ i x.val < b} from hES ▸ hx)) h
  have hTransfer (j : {j : ι // j ≠ i}) : ∃ (B : FramedInteriorCircleTube (J n) (OpenOverlapGlue e) (n + 1))
      (σ : OpenOverlapGlue e → ℝ),
      B.radius = (A j.val).radius ∧ Continuous σ ∧
      (∀ x : U₀, σ (openOverlapGlueInl e x) = ρ j.val x.val) ∧ (∀ y : K, σ (openOverlapGlueInr e y) = b) ∧
      (∀ z ∈ (A j.val).tube.source, ∃ x : U₀, x.val = (A j.val).tube z ∧ B.tube z = openOverlapGlueInl e x) ∧
      (∀ p v, ‖v‖ ≤ b → σ (B.tube (p, v)) = ‖v‖) ∧
      (∀ u ≤ b, σ ⁻¹' Iio u = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) := by
    obtain ⟨B, σ, hRadB, hσ, hLeft, hRight, hCoords, hRadius', hBelow'⟩ :=
      exists_transferred_framed_circle_tube_with_prescribed_radial_cutoff (A j.val) U₀ (hKeep j) e hL
        (hMiss j) (hRad j.val) (ρ j.val) (hρ j.val) (hRadius j.val) (hBelow j.val) (hOff j.val)
    exact ⟨B, σ, hRadB, hσ, hLeft, hRight, hCoords, fun p v hv => (hRadius' p v hv).2,
      fun u hu => (hBelow' u hu).2⟩
  choose B σ hRadB hσ hLeft hRight hCoords hRadiusB hBelowB using hTransfer
  have hTargets (j : {j : ι // j ≠ i}) : (B j).tube.target =
      openOverlapGlueInl e '' (Subtype.val ⁻¹' (A j.val).tube.target : Set U₀) := by
    have hSrc : (B j).tube.source = (A j.val).tube.source := by
      rw [(B j).tube_source, (A j.val).tube_source, hRadB]
    ext y
    rw [← (B j).tube.image_source_eq_target, hSrc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, he⟩ := hCoords j z hz
      exact ⟨x, show x.val ∈ (A j.val).tube.target from hx.symm ▸ (A j.val).tube.map_source hz, he.symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x', hx', he⟩ := hCoords j _ ((A j.val).tube.map_target hx)
      have hEq : x' = x := Subtype.ext (hx'.trans ((A j.val).tube.right_inv hx))
      exact ⟨(A j.val).tube.symm x.val, (A j.val).tube.map_target hx, he.trans (congrArg _ hEq)⟩
  have hDisjB : Pairwise (fun j k => Disjoint (B j).tube.target (B k).tube.target) := by
    intro j k hjk
    rw [hTargets, hTargets]
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := (openOverlapGlueInl_isOpenEmbedding e).injective he
    exact disjoint_left.mp (hDisj (fun h => hjk (Subtype.ext h))) hx (hxy ▸ hy)
  have hOffB (j : {j : ι // j ≠ i}) : EqOn (σ j) (fun _ => b) (B j).tube.targetᶜ := by
    intro z hz
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hLeft]
      exact hOff j.val (fun hx => hz (hTargets j ▸ ⟨x, hx, rfl⟩))
    · exact hRight j y
  let U := circleFamilySurgeryExterior a hρ
  let t := (a + b) / 2
  have ht : t ∈ Ioo a b := by dsimp [t]; constructor <;> linarith
  let z : Circle × Euc (n + 1) := (1, t • q₀.val)
  have hNorm : ‖z.2‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans ht.1), mem_sphere_zero_iff_norm.mp q₀.property, mul_one]
  have hz : z ∈ (A i).tube.source := (A i).tube_source.symm ▸ ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (ht.2.trans (hRad i)))⟩
  have hU (j : ι) : a < ρ j ((A i).tube z) := by
    by_cases hj : j = i
    · subst j
      rw [hRadius i z.1 z.2 (hNorm.trans_le ht.2.le), hNorm]
      exact ht.1
    · rw [hOff j (fun hx => disjoint_left.mp (hDisj (Ne.symm hj)) ((A i).tube.map_source hz) hx)]
      exact hab
  let : Nonempty U := ⟨⟨(A i).tube z, hU⟩⟩
  let : Nonempty K := ⟨⟨(0, q₀), show ‖(0 : ℂ)‖ < b from by simpa using ha.trans hab⟩⟩
  obtain ⟨T, hExt, hCap, hRest⟩ := exists_remaining_framed_family_surgery_cover A i ha hab hRad ρ hρ S U₀
    (fun _ => Iff.rfl) (openOverlapGlueInl e) (openOverlapGlueInr e)
    (openOverlapGlueInl_isOpenEmbedding e).injective (openOverlapGlueInr_isOpenEmbedding e).injective
    hL (openOverlapGlue_isLocalDiffeomorph_inclusions e he hei).2 (openOverlapGlue_cover e)
    (fun x y => (openOverlapGlueInl_eq_inr_iff e x y).trans (hGraph x y))
    B σ hσ hLeft hRight hRadiusB hCoords
  refine ⟨e, he, hei, hC, hT2, hES, hET, hGraph, ?_⟩
  exact ⟨B, σ, hσ, hDisjB, hRadB, hRadiusB, hBelowB, hOffB,
    hCoords, hLeft, hRight, T, hExt, hCap, hRest⟩

end

end Uniruledness.AbelianCover

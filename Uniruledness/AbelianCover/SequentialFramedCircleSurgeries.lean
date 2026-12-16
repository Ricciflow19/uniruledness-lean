import Uniruledness.AbelianCover.FramedCircleAnnulusRelation
import Uniruledness.AbelianCover.SuccessiveOpenOverlapCover

/-! Disjoint framed circle surgeries can be performed successively,
preserving both original annulus attachments in the resulting cover. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]

/-- The common exterior of two circle surgeries, using their specified
radial cutoffs. -/
def circlePairSurgeryExterior {M : Type} [TopologicalSpace M] (a : ℝ)
    {ρ₁ ρ₂ : M → ℝ} (hρ₁ : Continuous ρ₁) (hρ₂ : Continuous ρ₂) : Opens M :=
  ⟨{x | a < ρ₁ x ∧ a < ρ₂ x},
    (isOpen_lt continuous_const hρ₁).inter (isOpen_lt continuous_const hρ₂)⟩

/-- The result of the two surgeries has a smooth open cover with
the original common exterior and both framed annulus attachments. -/
structure FramedCirclePairSurgeryCover (A B : FramedInteriorCircleTube (J n) M (n + 1))
    (a b : ℝ) (U : Opens M) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Euc (n + 2)) Y] where
  exterior : U → Y
  firstCap : circleSurgeryCap n b → Y
  secondCap : circleSurgeryCap n b → Y
  exterior_injective : Injective exterior
  firstCap_injective : Injective firstCap
  secondCap_injective : Injective secondCap
  exterior_local : IsLocalDiffeomorph (J n) (J n) ∞ exterior
  firstCap_local :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    IsLocalDiffeomorph (J n) (J n) ∞ firstCap
  secondCap_local :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    IsLocalDiffeomorph (J n) (J n) ∞ secondCap
  first_overlap : ∀ x y, exterior x = firstCap y ↔ FramedCircleAnnulusRel A a b x.val y.val
  second_overlap : ∀ x y, exterior x = secondCap y ↔ FramedCircleAnnulusRel B a b x.val y.val
  disjoint_caps : Disjoint (range firstCap) (range secondCap)
  cover : ∀ z : Y, z ∈ range exterior ∪ (range firstCap ∪ range secondCap)

set_option maxHeartbeats 17800000 in
/-- Two surgeries with disjoint framed tubes, performed one after the
other, give the exact common exterior and the original two caps. -/
theorem exists_sequential_framedCircleSurgeries_pairCover
    (A B : FramedInteriorCircleTube (J n) M (n + 1))
    (hDisj : Disjoint A.tube.target B.tube.target) (q₀ : Sphere n)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbA : b < A.radius) (hbB : b < B.radius)
    (ρ₁ ρ₂ : M → ℝ) (hρ₁ : Continuous ρ₁) (hρ₂ : Continuous ρ₂)
    (hRadius₁ : ∀ p v, ‖v‖ ≤ b → ρ₁ (A.tube (p, v)) = ‖v‖)
    (hRadius₂ : ∀ p v, ‖v‖ ≤ b → ρ₂ (B.tube (p, v)) = ‖v‖)
    (hBelow₁ : ρ₁ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hBelow₂ : ∀ c ≤ b, ρ₂ ⁻¹' Iio c = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) c))
    (hOff₂ : EqOn ρ₂ (fun _ => b) B.tube.targetᶜ) :
    let U := circlePairSurgeryExterior a hρ₁ hρ₂
    let U₁ : Opens M := ⟨{x | a < ρ₁ x}, isOpen_lt continuous_const hρ₁⟩
    let K := circleSurgeryCap n b
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCap_isManifold n b
    ∃ (e₁ : OpenPartialHomeomorph U₁ K)
      (he₁ : ContMDiffOn (J n) (J n) ∞ e₁ e₁.source)
      (hei₁ : ContMDiffOn (J n) (J n) ∞ e₁.symm e₁.target),
      letI := openOverlapChartedSpace (E := Euc (n + 2)) e₁
      letI := openOverlapGlue_isManifold e₁ he₁ hei₁
      CompactSpace (OpenOverlapGlue e₁) ∧ T2Space (OpenOverlapGlue e₁) ∧
      e₁.source = {x | ρ₁ x.val < b} ∧ e₁.target = {y | a < ‖y.val.1‖} ∧
      (∀ x y, x ∈ e₁.source ∧ e₁ x = y ↔ FramedCircleAnnulusRel A a b x.val y.val) ∧
      ∃ (B' : FramedInteriorCircleTube (J n) (OpenOverlapGlue e₁) (n + 1))
        (σ : OpenOverlapGlue e₁ → ℝ) (hσ : Continuous σ),
        B'.radius = B.radius ∧
        (∀ p v, ‖v‖ ≤ b → σ (B'.tube (p, v)) = ‖v‖) ∧
        (σ ⁻¹' Iio b = B'.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b)) ∧
        (∀ z ∈ B.tube.source, ∃ x : U₁,
          x.val = B.tube z ∧ B'.tube z = openOverlapGlueInl e₁ x) ∧
        ∃ (hLeft : ∀ x : U₁, σ (openOverlapGlueInl e₁ x) = ρ₂ x.val)
          (hRight : ∀ y : K, σ (openOverlapGlueInr e₁ y) = b),
        let U₂ : Opens (OpenOverlapGlue e₁) := ⟨{x | a < σ x}, isOpen_lt continuous_const hσ⟩
        ∃ (e₂ : OpenPartialHomeomorph U₂ K)
          (he₂ : ContMDiffOn (J n) (J n) ∞ e₂ e₂.source)
          (hei₂ : ContMDiffOn (J n) (J n) ∞ e₂.symm e₂.target),
          letI := openOverlapChartedSpace (E := Euc (n + 2)) e₂
          letI := openOverlapGlue_isManifold e₂ he₂ hei₂
          CompactSpace (OpenOverlapGlue e₂) ∧ T2Space (OpenOverlapGlue e₂) ∧
          e₂.source = {x | σ x.val < b} ∧ e₂.target = {y | a < ‖y.val.1‖} ∧
          (∀ x y, x ∈ e₂.source ∧ e₂ x = y ↔ FramedCircleAnnulusRel B' a b x.val y.val) ∧
          ∃ S : FramedCirclePairSurgeryCover A B a b U (OpenOverlapGlue e₂),
            (∀ x : U, let z : U₁ := ⟨x.val, x.property.1⟩;
              S.exterior x = openOverlapGlueInl e₂ ⟨openOverlapGlueInl e₁ z, by
                change a < σ (openOverlapGlueInl e₁ z)
                rw [hLeft]
                exact x.property.2⟩) ∧
            (∀ y : K, S.firstCap y =
              openOverlapGlueInl e₂ ⟨openOverlapGlueInr e₁ y, by
                change a < σ (openOverlapGlueInr e₁ y)
                rw [hRight]
                exact hab⟩) ∧
            S.secondCap = openOverlapGlueInr e₂ := by
  intro U U₁ K
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  obtain ⟨e₁, hES₁, hET₁, hSwap₁, _, hPolar₁, he₁, hei₁, hComp₁, hT2₁, hLocal₁⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff A q₀ ha hab hbA ρ₁ hρ₁ hRadius₁ hBelow₁
  let := openOverlapChartedSpace (E := Euc (n + 2)) e₁
  let := openOverlapGlue_isManifold e₁ he₁ hei₁
  let := hComp₁
  let := hT2₁
  have hA (x : M) (hx : ρ₁ x < b) : x ∈ A.tube.target := by
    obtain ⟨z, hz, rfl⟩ := hBelow₁ ▸ (show x ∈ ρ₁ ⁻¹' Iio b from hx)
    exact A.tube.map_source (A.tube_source.symm ▸ ⟨hz.1, ball_subset_ball hbA.le hz.2⟩)
  have hKeep : B.tube.target ⊆ U₁ := by
    intro x hx
    have hb : b ≤ ρ₁ x := le_of_not_gt (fun h => Set.disjoint_left.mp hDisj (hA x h) hx)
    exact hab.trans_le hb
  have hMiss (x : U₁) (hx : x ∈ e₁.source) : x.val ∉ B.tube.target :=
    fun h => Set.disjoint_left.mp hDisj (hA x.val (by
      rw [hES₁] at hx
      exact hx)) h
  obtain ⟨B', σ, hB', hσ, hLeft, hRight, hCoords, hRadius', hBelow'⟩ :=
    exists_transferred_framed_circle_tube_with_prescribed_radial_cutoff B U₁ hKeep e₁ hLocal₁
      hMiss hbB ρ₂ hρ₂ hRadius₂ hBelow₂ hOff₂
  let U₂ : Opens (OpenOverlapGlue e₁) := ⟨{x | a < σ x}, isOpen_lt continuous_const hσ⟩
  obtain ⟨e₂, hES₂, hET₂, hSwap₂, _, hPolar₂, he₂, hei₂, hComp₂, hT2₂, _⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff B' q₀ ha hab (hB'.symm ▸ hbB)
      σ hσ (fun p v hv => (hRadius' p v hv).2) (hBelow' b le_rfl).2
  let := openOverlapChartedSpace (E := Euc (n + 2)) e₂
  let := openOverlapGlue_isManifold e₂ he₂ hei₂
  have hRetain (y : K) : openOverlapGlueInr e₁ y ∈ U₂ := by
    change a < σ (openOverlapGlueInr e₁ y)
    rw [hRight]
    exact hab
  have hNoCap (y : K) : (⟨openOverlapGlueInr e₁ y, hRetain y⟩ : U₂) ∉ e₂.source := by
    rw [hES₂]
    change ¬ σ (openOverlapGlueInr e₁ y) < b
    rw [hRight]
    exact lt_irrefl _
  have hGraph₁ := framedCircleSurgery_overlap_iff_annulusRel A ha hbA ρ₁ hρ₁
    hRadius₁ e₁ hES₁ hSwap₁ hPolar₁
  have hGraph₂ := framedCircleSurgery_overlap_iff_annulusRel B' ha (hB'.symm ▸ hbB) σ hσ
    (fun p v hv => (hRadius' p v hv).2) e₂ hES₂ hSwap₂ hPolar₂
  refine ⟨e₁, he₁, hei₁, hComp₁, hT2₁, hES₁, hET₁, hGraph₁, B', σ, hσ, hB',
    fun p v hv => (hRadius' p v hv).2, (hBelow' b le_rfl).2, hCoords, hLeft, hRight, e₂, he₂, hei₂, hComp₂, hT2₂, hES₂, hET₂, hGraph₂, ?_⟩
  obtain ⟨hF, hG, hH, hFD, hGD, hHD, hFG, hFH, hDis, hCover⟩ :=
    exists_three_piece_cover_of_successive_openOverlap_gluings e₁ he₁ hei₁ U₂ e₂
      hRetain hNoCap he₂ hei₂
  let W : Opens U₁ := ⟨openOverlapGlueInl e₁ ⁻¹' U₂, U₂.isOpen.preimage
    (openOverlapGlueInl_isOpenEmbedding e₁).continuous⟩
  have hU₁ (x : U) : x.val ∈ U₁ := x.property.1
  let d (x : U) : U₁ := ⟨x.val, hU₁ x⟩
  have hd (x : U) : d x ∈ W := by
    change a < σ (openOverlapGlueInl e₁ (d x))
    rw [hLeft]
    exact x.property.2
  let c (x : U) : W := ⟨d x, hd x⟩
  have hCInj : Injective c := fun _ _ h => Subtype.ext (congrArg (fun y : W => y.val.val) h)
  have hCSurj : Surjective c := by
    intro x
    have hx : a < σ (openOverlapGlueInl e₁ x.val) := x.property
    rw [hLeft] at hx
    exact ⟨⟨x.val.val, x.val.property, hx⟩, rfl⟩
  have hDD : IsLocalDiffeomorph (J n) (J n) ∞ d :=
    isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := J n) U) U₁ hU₁
  have hCD : IsLocalDiffeomorph (J n) (J n) ∞ c := isLocalDiffeomorph_to_opens hDD W hd
  let f (x : W) := openOverlapGlueInl e₂ (⟨openOverlapGlueInl e₁ x.val, x.property⟩ : U₂)
  let g (y : K) := openOverlapGlueInl e₂ (⟨openOverlapGlueInr e₁ y, hRetain y⟩ : U₂)
  let h := openOverlapGlueInr e₂
  refine ⟨⟨f ∘ c, g, h, hF.comp hCInj, hG, hH,
    fun x => (hCD x).comp _ _ (hFD (c x)), hGD, hHD, ?_, ?_, hDis, ?_⟩,
    fun _ => rfl, fun _ => rfl, rfl⟩
  · intro x y
    exact (hFG (c x) y).trans (hGraph₁ (d x) y)
  · intro x y
    exact (hFH (c x) y).trans ((hGraph₂ ⟨openOverlapGlueInl e₁ (d x), hd x⟩ y).trans
      (framedCircleAnnulusRel_transfer B B' U₁ _ (openOverlapGlueInl_isOpenEmbedding e₁).injective
        hCoords ha hbB (d x) y.val))
  · intro z
    rcases hCover z with ⟨x, hx⟩ | hz
    · obtain ⟨v, rfl⟩ := hCSurj x
      exact Or.inl ⟨v, hx⟩
    · exact Or.inr hz

end

end Uniruledness.AbelianCover

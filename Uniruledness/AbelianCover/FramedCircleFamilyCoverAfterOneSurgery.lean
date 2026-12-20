import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedCircleTubeCutoffRetainedTransfer

/-! After one surgery of a simultaneous family, the original final
manifold is a family surgery on the remaining transferred tubes. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M W Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) W] [IsManifold (J n) ∞ W]
  [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Peel off one framed surgery. The common exterior on the partially
surgered manifold consists of the original exterior and that first
cap. The remaining caps and their exact annulus graphs are preserved. -/
theorem exists_remaining_framed_family_surgery_cover
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    [Nonempty (circleFamilySurgeryExterior a hρ)] [Nonempty (circleSurgeryCap n b)]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (U₀ : Opens M) (hU₀ : ∀ x : M, x ∈ U₀ ↔ a < ρ i x) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    ∀ (L : U₀ → W) (R : circleSurgeryCap n b → W),
      Injective L → Injective R → IsLocalDiffeomorph (J n) (J n) ∞ L →
      IsLocalDiffeomorph (J n) (J n) ∞ R →
      (∀ z : W, z ∈ range L ∪ range R) →
      (∀ x y, L x = R y ↔ FramedCircleAnnulusRel (A i) a b x.val y.val) →
      ∀ (B : {j : ι // j ≠ i} → FramedInteriorCircleTube (J n) W (n + 1))
        (σ : {j : ι // j ≠ i} → W → ℝ) (hσ : ∀ j, Continuous (σ j)),
        (∀ j x, σ j (L x) = ρ j.val x.val) →
        (∀ j y, σ j (R y) = b) →
        (∀ j p v, ‖v‖ ≤ b → σ j ((B j).tube (p, v)) = ‖v‖) →
        (∀ j z, z ∈ (A j.val).tube.source → ∃ x : U₀,
          x.val = (A j.val).tube z ∧ (B j).tube z = L x) →
        ∃ T : FramedCircleFamilySurgeryCover B a b (circleFamilySurgeryExterior a hσ) Y,
          (∀ (x : circleFamilySurgeryExterior a hρ) (z : circleFamilySurgeryExterior a hσ),
            z.val = L ⟨x.val, (hU₀ x.val).mpr (x.property i)⟩ → T.exterior z = S.exterior x) ∧
          (∀ y (z : circleFamilySurgeryExterior a hσ), z.val = R y → T.exterior z = S.cap i y) ∧
          ∀ j y, T.cap j y = S.cap j.val y := by
  let K := circleSurgeryCap n b
  let U := circleFamilySurgeryExterior a hρ
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  intro L R hLInj hRInj hL hR hPartialCover hGraph B σ hσ hLeft hRight hRadius hCoords
  let U' := circleFamilySurgeryExterior a hσ
  let d (x : U) : U₀ := ⟨x.val, (hU₀ x.val).mpr (x.property i)⟩
  have hd (x : U) : L (d x) ∈ U' := fun j => (hLeft j (d x)).symm ▸ x.property j.val
  have hK (y : K) : R y ∈ U' := fun j => (hRight j y).symm ▸ hab
  let f (x : U) : U' := ⟨L (d x), hd x⟩
  let g (y : K) : U' := ⟨R y, hK y⟩
  let Z : Opens Y := ⟨range S.exterior ∪ range (S.cap i),
    S.exterior_local.image.isOpen.union (S.cap_local i).image.isOpen⟩
  let f' (x : U) : Z := ⟨S.exterior x, Or.inl (mem_range_self _)⟩
  let g' (y : K) : Z := ⟨S.cap i y, Or.inr (mem_range_self _)⟩
  have hFD : IsLocalDiffeomorph (J n) (J n) ∞ f := by
    have hD : IsLocalDiffeomorph (J n) (J n) ∞ d :=
      isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := J n) U) U₀ (fun x => (hU₀ x.val).mpr (x.property i))
    exact isLocalDiffeomorph_to_opens (fun x => (hD x).comp _ _ (hL (d x))) U' hd
  have hGD : IsLocalDiffeomorph (J n) (J n) ∞ g := isLocalDiffeomorph_to_opens hR U' hK
  have hFD' : IsLocalDiffeomorph (J n) (J n) ∞ f' :=
    isLocalDiffeomorph_to_opens S.exterior_local Z (fun x => (f' x).property)
  have hGD' : IsLocalDiffeomorph (J n) (J n) ∞ g' :=
    isLocalDiffeomorph_to_opens (S.cap_local i) Z (fun y => (g' y).property)
  have hFInj : Injective f := fun x y h => Subtype.ext (congrArg (Subtype.val : U₀ → M) (hLInj (congrArg Subtype.val h)))
  have hGInj : Injective g := fun _ _ h => hRInj (congrArg Subtype.val h)
  have hFInj' : Injective f' := fun _ _ h => S.exterior_injective (congrArg Subtype.val h)
  have hGInj' : Injective g' := fun _ _ h => S.cap_injective i (congrArg Subtype.val h)
  have hCoverU' (z : U') : z ∈ range f ∪ range g := by
    rcases hPartialCover z.val with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hxU : x.val ∈ U := by
        intro j
        by_cases hj : j = i
        · subst j
          exact (hU₀ x.val).mp x.property
        · let j' : {j : ι // j ≠ i} := ⟨j, hj⟩
          have hz := z.property j'
          change a < σ j' z.val at hz
          rw [← hx, hLeft] at hz
          exact hz
      let x' : U := ⟨x.val, hxU⟩
      exact Or.inl ⟨x', Subtype.ext hx⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩
  have hCoverW (z : Z) : z ∈ range f' ∪ range g' := by
    rcases z.property with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩
  have hRel (x : U) (y : K) : f x = g y ↔ f' x = g' y := by
    have h₁ : f x = g y ↔ L (d x) = R y :=
      ⟨congrArg (Subtype.val : U' → W), fun h => Subtype.ext (show (f x).val = (g y).val from h)⟩
    have h₂ : S.exterior x = S.cap i y ↔ f' x = g' y :=
      ⟨fun h => Subtype.ext (show (f' x).val = (g' y).val from h), congrArg (Subtype.val : Z → Y)⟩
    exact h₁.trans ((hGraph (d x) y).trans ((S.overlap i x y).symm.trans h₂))
  obtain ⟨D, hD₁, hD₂⟩ := exists_diffeomorph_of_matching_local_diffeomorph_covers
    f g f' g' hFInj hGInj hFInj' hGInj' hFD hGD hFD' hGD' hCoverU' hCoverW hRel
  let ext : U' → Y := Subtype.val ∘ D
  have hExtD : IsLocalDiffeomorph (J n) (J n) ∞ ext := isLocalDiffeomorph_inclusion_comp_diffeomorph Z D
  have hExtInj : Injective ext := Subtype.val_injective.comp D.injective
  have hF (x : U) : ext (f x) = S.exterior x := congrArg Subtype.val (hD₁ x)
  have hG (y : K) : ext (g y) = S.cap i y := congrArg Subtype.val (hD₂ y)
  have hOverlap (j : {j : ι // j ≠ i}) (z : U') (y : K) :
      ext z = S.cap j.val y ↔ FramedCircleAnnulusRel (B j) a b z.val y.val := by
    rcases hCoverU' z with ⟨x, rfl⟩ | ⟨y', rfl⟩
    · rw [hF]
      exact (S.overlap j.val x y).trans
        (framedCircleAnnulusRel_transfer (A j.val) (B j) U₀ L hLInj (hCoords j) ha (hRad j.val) (d x) y.val).symm
    · rw [hG]
      apply iff_of_false
      · intro he
        exact (disjoint_left.mp (S.disjoint_caps (Ne.symm j.property))) (mem_range_self y') ⟨y, he.symm⟩
      · rintro ⟨r, p, q, hr, he, _⟩
        have hNorm : ‖r • q.val‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
        have h := congrArg (σ j) he
        change σ j (R y') = σ j ((B j).tube (p, r • q.val)) at h
        rw [hRight, hRadius j p _ (hNorm.trans_le hr.2.le), hNorm] at h
        exact hr.2.ne h.symm
  have hCoverY (z : Y) : z ∈ range ext ∪ ⋃ j : {j : ι // j ≠ i}, range (S.cap j.val) := by
    rcases S.cover z with ⟨x, rfl⟩ | hz
    · exact Or.inl ⟨f x, hF x⟩
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.mp hz
      by_cases hj : j = i
      · subst j
        exact Or.inl ⟨g y, hG y⟩
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, mem_range_self y⟩)
  refine ⟨⟨ext, fun j => S.cap j.val, hExtInj, fun j => S.cap_injective j.val,
    hExtD, fun j => S.cap_local j.val, hOverlap, fun j j' h => S.disjoint_caps (fun he => h (Subtype.ext he)),
    hCoverY⟩, ?_, ?_, fun _ _ => rfl⟩
  · intro x z hz
    exact (congrArg ext (Subtype.ext hz : z = f x)).trans (hF x)
  · intro y z hz
    exact (congrArg ext (Subtype.ext hz : z = g y)).trans (hG y)

end

end Uniruledness.AbelianCover

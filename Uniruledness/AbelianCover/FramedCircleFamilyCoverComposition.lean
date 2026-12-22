import Uniruledness.AbelianCover.FramedCircleFamilyCoverAfterOneSurgery

/-! Reassemble an exact simultaneous framed circle surgery cover
from a single first surgery and the remaining family. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M W Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) W]
  [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 10000000 in
/-- A first framed circle surgery followed by surgeries on the
transferred family is an exact framed surgery cover on the original
manifold. Its cap maps are precisely the prescribed cap maps. -/
theorem exists_composed_framedCircleFamilySurgeryCover
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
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
        ∀ T : FramedCircleFamilySurgeryCover B a b (circleFamilySurgeryExterior a hσ) Y,
          ∃ S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y,
            (∀ x : circleFamilySurgeryExterior a hρ, ∀ z : circleFamilySurgeryExterior a hσ,
              z.val = L ⟨x.val, (hU₀ x.val).mpr (x.property i)⟩ → S.exterior x = T.exterior z) ∧
            (∀ y z, z.val = R y → S.cap i y = T.exterior z) ∧
            ∀ j : {j : ι // j ≠ i}, ∀ y, S.cap j.val y = T.cap j y := by
  classical
  let U := circleFamilySurgeryExterior a hρ
  let K := circleSurgeryCap n b
  let := circleSurgeryCapEuclideanChartedSpace n b
  intro L R hLInj hRInj hL hR hCover hGraph B σ hσ hLeft hRight hRadius hCoords T
  let U' := circleFamilySurgeryExterior a hσ
  let d (x : U) : U₀ := ⟨x.val, (hU₀ x.val).mpr (x.property i)⟩
  have hd (x : U) : L (d x) ∈ U' := fun j => (hLeft j (d x)).symm ▸ x.property j.val
  have hK (y : K) : R y ∈ U' := fun j => (hRight j y).symm ▸ hab
  let f (x : U) : U' := ⟨L (d x), hd x⟩
  let g (y : K) : U' := ⟨R y, hK y⟩
  have hFD : IsLocalDiffeomorph (J n) (J n) ∞ f := by
    have hD : IsLocalDiffeomorph (J n) (J n) ∞ d :=
      isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := J n) U) U₀
        (fun x => (hU₀ x.val).mpr (x.property i))
    exact isLocalDiffeomorph_to_opens (fun x => (hD x).comp _ _ (hL (d x))) U' hd
  have hGD : IsLocalDiffeomorph (J n) (J n) ∞ g := isLocalDiffeomorph_to_opens hR U' hK
  have hFInj : Injective f :=
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : U₀ → M) (hLInj (congrArg (Subtype.val : U' → W) h)))
  have hGInj : Injective g := fun _ _ h => hRInj (congrArg Subtype.val h)
  have hCoverU' (z : U') : z ∈ range f ∪ range g := by
    rcases hCover z.val with ⟨x, hx⟩ | ⟨y, hy⟩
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
      exact Or.inl ⟨⟨x.val, hxU⟩, Subtype.ext hx⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩
  let cap (j : ι) (y : K) := if h : j = i then T.exterior (g y) else T.cap ⟨j, h⟩ y
  have hCapI (y : K) : cap i y = T.exterior (g y) := dite_eq_left rfl
  have hCapRest (j : {j : ι // j ≠ i}) (y : K) : cap j.val y = T.cap j y := dite_eq_right j.property
  have hCapInj (j : ι) : Injective (cap j) := by
    by_cases h : j = i
    · subst j
      rw [show cap i = T.exterior ∘ g from funext hCapI]
      exact T.exterior_injective.comp hGInj
    · rw [show cap j = T.cap ⟨j, h⟩ from funext (hCapRest ⟨j, h⟩)]
      exact T.cap_injective ⟨j, h⟩
  have hCapD (j : ι) : IsLocalDiffeomorph (J n) (J n) ∞ (cap j) := by
    by_cases h : j = i
    · subst j
      have he : cap i = T.exterior ∘ g := funext hCapI
      rw [he]
      exact fun y => (hGD y).comp _ _ (T.exterior_local (g y))
    · rw [show cap j = T.cap ⟨j, h⟩ from funext (hCapRest ⟨j, h⟩)]
      exact T.cap_local ⟨j, h⟩
  have hMiss (j : {j : ι // j ≠ i}) (y z : K) : T.exterior (g y) ≠ T.cap j z := by
    intro he
    obtain ⟨r, p, q, hr, hEq, _⟩ := (T.overlap j (g y) z).mp he
    have hNorm : ‖r • q.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have h := congrArg (σ j) hEq
    change σ j (R y) = σ j ((B j).tube (p, r • q.val)) at h
    rw [hRight, hRadius j p _ (hNorm.trans_le hr.2.le), hNorm] at h
    exact hr.2.ne h.symm
  let S : FramedCircleFamilySurgeryCover A a b U Y :=
    { exterior := T.exterior ∘ f
      cap := cap
      exterior_injective := T.exterior_injective.comp hFInj
      cap_injective := hCapInj
      exterior_local := fun x => (hFD x).comp _ _ (T.exterior_local (f x))
      cap_local := hCapD
      overlap := by
        intro j x y
        by_cases h : j = i
        · subst j
          rw [hCapI]
          change T.exterior (f x) = T.exterior (g y) ↔ _
          rw [T.exterior_injective.eq_iff]
          exact (show f x = g y ↔ L (d x) = R y from ⟨congrArg (Subtype.val : U' → W), fun he => Subtype.ext (show (f x).val = (g y).val from he)⟩).trans
            (hGraph (d x) y)
        · let j' : {j : ι // j ≠ i} := ⟨j, h⟩
          rw [hCapRest j']
          exact (T.overlap j' (f x) y).trans
            (framedCircleAnnulusRel_transfer (A j) (B j') U₀ L hLInj (hCoords j') ha (hRad j) (d x) y.val)
      disjoint_caps := by
        intro j k hjk
        apply disjoint_left.mpr
        rintro y ⟨v, rfl⟩ ⟨w, he⟩
        by_cases h : j = i
        · subst j
          rw [hCapI, hCapRest ⟨k, Ne.symm hjk⟩] at he
          exact hMiss ⟨k, Ne.symm hjk⟩ v w he.symm
        · by_cases h' : k = i
          · subst k
            rw [hCapI, hCapRest ⟨j, h⟩] at he
            exact hMiss ⟨j, h⟩ w v he
          · rw [hCapRest ⟨j, h⟩, hCapRest ⟨k, h'⟩] at he
            exact disjoint_left.mp (T.disjoint_caps (show (⟨j, h⟩ : {j : ι // j ≠ i}) ≠ ⟨k, h'⟩ from
              fun hEq => hjk (congrArg Subtype.val hEq))) (mem_range_self v) ⟨w, he⟩
      cover := by
        intro z
        rcases T.cover z with ⟨x, rfl⟩ | hz
        · rcases hCoverU' x with ⟨x', rfl⟩ | ⟨y, rfl⟩
          · exact Or.inl (mem_range_self x')
          · exact Or.inr (mem_iUnion.mpr ⟨i, y, hCapI y⟩)
        · obtain ⟨j, y, rfl⟩ := mem_iUnion.mp hz
          exact Or.inr (mem_iUnion.mpr ⟨j.val, y, hCapRest j y⟩) }
  refine ⟨S, ?_, ?_, hCapRest⟩
  · intro x z hz
    exact congrArg T.exterior (Subtype.ext hz : z = f x).symm
  · intro y z hz
    exact (hCapI y).trans (congrArg T.exterior (Subtype.ext hz : z = g y).symm)

end

end Uniruledness.AbelianCover

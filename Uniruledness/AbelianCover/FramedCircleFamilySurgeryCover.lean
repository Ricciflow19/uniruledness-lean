import Uniruledness.AbelianCover.FramedCirclePairCoverComparison
import Uniruledness.AbelianCover.FramedCircleMorseExterior

/-! An arbitrary finite family of disjoint framed circle surgeries
has one exact exterior and an indexed family of original cap maps. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

/-- The exterior from which each of the specified closed framed disks
has been removed. -/
def circleFamilySurgeryExterior {M ι : Type} [TopologicalSpace M] [Finite ι]
    (a : ℝ) {ρ : ι → M → ℝ} (hρ : ∀ i, Continuous (ρ i)) : Opens M :=
  ⟨{x | ∀ i, a < ρ i x}, by
    rw [show {x | ∀ i, a < ρ i x} = ⋂ i, {x | a < ρ i x} from by
      ext x
      constructor
      · intro hx
        exact mem_iInter.mpr hx
      · intro hx
        exact mem_iInter.mp hx]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (hρ i))⟩

variable {M ι : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

/-- The common exterior and all the annulus attachments characterize
the original cap pieces in a simultaneous surgery. -/
structure FramedCircleFamilySurgeryCover (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (a b : ℝ) (U : Opens M) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Euc (n + 2)) Y] where
  exterior : U → Y
  cap : ι → circleSurgeryCap n b → Y
  exterior_injective : Injective exterior
  cap_injective : ∀ i, Injective (cap i)
  exterior_local : IsLocalDiffeomorph (J n) (J n) ∞ exterior
  cap_local : letI := circleSurgeryCapEuclideanChartedSpace n b
    ∀ i, IsLocalDiffeomorph (J n) (J n) ∞ (cap i)
  overlap : ∀ i x y, exterior x = cap i y ↔ FramedCircleAnnulusRel (A i) a b x.val y.val
  disjoint_caps : Pairwise (fun i j => Disjoint (range (cap i)) (range (cap j)))
  cover : ∀ z : Y, z ∈ range exterior ∪ ⋃ i, range (cap i)

/-- The Morse exterior equals the exterior defined by the radial
cutoffs for every individual frame. -/
theorem circleFamilySurgeryExterior_eq_morseExterior [Finite ι]
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) {a b : ℝ} (hab : a < b)
    {ρ : ι → M → ℝ} (hρ : ∀ i, Continuous (ρ i))
    {σ : M → ℝ} (hσ : Continuous σ)
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (s : ℝ) (hClosed : {x | σ x ≤ s} = ⋃ i, (A i).tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a)) :
    circleFamilySurgeryExterior a hρ = ⟨{x | s < σ x}, isOpen_lt continuous_const hσ⟩ := by
  ext x
  have hClosed' (i : ι) : {x | ρ i x ≤ a} = (A i).tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a) :=
    framedCircleCutoff_closedSublevel (A i) hab (ρ i) (hRadius i) (hBelow i)
  have hMem : σ x ≤ s ↔ ∃ i, ρ i x ≤ a := by
    change x ∈ {x | σ x ≤ s} ↔ ∃ i, x ∈ {x | ρ i x ≤ a}
    rw [hClosed]
    simp only [← hClosed', mem_iUnion]
  change (∀ i, a < ρ i x) ↔ s < σ x
  simp only [← not_le, hMem, not_exists]

namespace FramedCircleFamilySurgeryCover

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (Euc (n + 2)) Y] [ChartedSpace (Euc (n + 2)) Z]
  {A : ι → FramedInteriorCircleTube (J n) M (n + 1)} {a b : ℝ} {U : Opens M}

/-- Assemble the cap maps into one map on the disjoint union. -/
def capMap (S : FramedCircleFamilySurgeryCover A a b U Y) : (Σ _ : ι, circleSurgeryCap n b) → Y :=
  fun z => S.cap z.1 z.2

theorem capMap_injective (S : FramedCircleFamilySurgeryCover A a b U Y) : Injective S.capMap := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  by_cases he : i = j
  · subst j
    exact congrArg (Sigma.mk i) (S.cap_injective i h)
  · exact ((disjoint_left.mp (S.disjoint_caps he)) (mem_range_self x) ⟨y, h.symm⟩).elim

theorem capMap_range (S : FramedCircleFamilySurgeryCover A a b U Y) :
    range S.capMap = ⋃ i, range (S.cap i) := by
  ext z
  constructor
  · rintro ⟨⟨i, y⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, mem_range_self y⟩
  · intro h
    obtain ⟨i, y, rfl⟩ := mem_iUnion.mp h
    exact ⟨⟨i, y⟩, rfl⟩

theorem capMap_local (S : FramedCircleFamilySurgeryCover A a b U Y) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI : ChartedSpace (Euc (n + 2)) (Σ _ : ι, circleSurgeryCap n b) := sigmaManifoldChartedSpace
    IsLocalDiffeomorph (J n) (J n) ∞ S.capMap := by
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  exact sigmaManifold_isLocalDiffeomorph_of_pieces _ S.cap_local

set_option maxHeartbeats 5500000 in
/-- Two realizations of the same family surgery are diffeomorphic,
with the common exterior and each cap matched pointwise. -/
theorem exists_diffeomorph [IsManifold (J n) ∞ M] [Nonempty U] [Nonempty ι]
    [Nonempty (circleSurgeryCap n b)]
    (S : FramedCircleFamilySurgeryCover A a b U Y)
    (T : FramedCircleFamilySurgeryCover A a b U Z) :
    ∃ D : Y ≃ₘ^∞⟮J n, J n⟯ Z,
      (∀ x, D (S.exterior x) = T.exterior x) ∧ ∀ i y, D (S.cap i y) = T.cap i y := by
  let K := circleSurgeryCap n b
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let := sigmaManifoldChartedSpace (E := Euc (n + 2)) (X := fun _ : ι => K)
  let := sigmaManifold_isManifold (E := Euc (n + 2)) (X := fun _ : ι => K)
  let : Nonempty (Σ _ : ι, K) := ⟨⟨Classical.choice inferInstance, Classical.choice inferInstance⟩⟩
  have hCoverS (z : Y) : z ∈ range S.exterior ∪ range S.capMap := S.capMap_range.symm ▸ S.cover z
  have hCoverT (z : Z) : z ∈ range T.exterior ∪ range T.capMap := T.capMap_range.symm ▸ T.cover z
  have hRel (x : U) (z : Σ _ : ι, K) : S.exterior x = S.capMap z ↔ T.exterior x = T.capMap z :=
    (S.overlap z.1 x z.2).trans (T.overlap z.1 x z.2).symm
  obtain ⟨D, hExt, hCap⟩ := exists_diffeomorph_of_matching_local_diffeomorph_covers
    S.exterior S.capMap T.exterior T.capMap S.exterior_injective S.capMap_injective
    T.exterior_injective T.capMap_injective S.exterior_local S.capMap_local
    T.exterior_local T.capMap_local hCoverS hCoverT hRel
  exact ⟨D, hExt, fun i y => hCap ⟨i, y⟩⟩

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover

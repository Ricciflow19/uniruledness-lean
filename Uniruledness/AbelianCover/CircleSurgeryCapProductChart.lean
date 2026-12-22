import Uniruledness.AbelianCover.CircleSurgeryCapNormalDisk
import Uniruledness.AbelianCover.CircleSurgeryTraceOverlap
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-! The actual cap of a marked circle surgery is a smooth product
open parametrization, preserving both belt and normal disk. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H := J (Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1
private abbrev P := (J ℂ).prod (𝓡 4)

local instance capProductBeltDimension : Fact (finrank ℝ (Euc 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace (Euc 6) M] [ChartedSpace (Euc 6) Y]
  {A : ι → FramedInteriorCircleTube H M 5}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 7500000 in
/-- The actual cap inclusion is the restriction of a smooth open
product parametrization, with its coordinates fixed exactly. -/
theorem exists_cap_product_openParametrization
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hb : 0 < b) (i : ι) (q : Belt) :
    ∃ T : OpenPartialHomeomorph (ℂ × Belt) Y,
      T.source = (circleSurgeryCap 4 b : Set (ℂ × Belt)) ∧
      (∀ z : circleSurgeryCap 4 b, T z.val = S.cap i z) ∧
      ContMDiffOn P H ∞ T T.source ∧ ContMDiffOn H P ∞ T.symm T.target := by
  let K := circleSurgeryCap 4 b
  let : ChartedSpace (ℂ × Euc 4) K := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc 4)) K)
  have hN : IsManifold P ∞ K := by infer_instance
  let : IsManifold (J (ℂ × Euc 4)) ∞ K := by
    rw [show J (ℂ × Euc 4) = P from modelWithCornersSelf_prod]
    exact hN
  let := circleSurgeryCapEuclideanChartedSpace 4 b
  let := circleSurgeryCap_isManifold 4 b
  let D := diffeomorphToRealLinearChartedSpace (M := K) (n := ∞) (circleSurgeryCapModelCoordinates 4)
  have hj : IsLocalDiffeomorph P H ∞ (S.cap i) := by
    rw [← show J (ℂ × Euc 4) = P from modelWithCornersSelf_prod]
    exact fun z => (D.isLocalDiffeomorph z).comp _ _ (S.cap_local i (D z))
  let U := hj.image
  let E := IsLocalDiffeomorph.diffeomorphToOpenRange hj (S.cap_injective i)
  let z₀ : K := ⟨(0, q), by change ‖(0 : ℂ)‖ < b; simpa using hb⟩
  let k := opensInclusion_partialDiffeomorph (I := P) K ⟨z₀⟩
  let j := opensInclusion_partialDiffeomorph (I := H) U ⟨E z₀⟩
  let T := (k.symm.trans E.toPartialDiffeomorph).trans j
  have hk : k.target = (K : Set (ℂ × Belt)) :=
    Opens.openPartialHomeomorphSubtypeCoe_target K _
  have hSrc (z : ℂ × Belt) : z ∈ T.source ↔ z ∈ K := by
    change ((z ∈ k.target ∧ k.symm z ∈ (univ : Set K)) ∧ E (k.symm z) ∈ (univ : Set U)) ↔ z ∈ K
    simp [hk]
  have hT (z : K) : T z.val = S.cap i z := by
    change (E (k.symm z.val)).val = S.cap i z
    rw [show k.symm z.val = z from k.left_inv (mem_univ z)]
    rfl
  exact ⟨T.toOpenPartialHomeomorph, Set.ext hSrc, hT, T.contMDiffOn_toFun, T.contMDiffOn_invFun⟩

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover

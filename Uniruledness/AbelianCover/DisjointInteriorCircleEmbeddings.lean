import Uniruledness.AbelianCover.InteriorOrientedCircleTube
import Mathlib.Topology.Metrizable.Basic

/-! A finite family of circle maps can be moved simultaneously to
disjoint smooth embedded representatives in the interior. -/

namespace Uniruledness.AbelianCover

open Function Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {ι H M D : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (J : ModelWithCorners ℝ D H) [IsManifold J ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]

set_option maxHeartbeats 6500000 in
/-- Simultaneous general position for a finite family of circles in
the interior of a compact collared manifold. -/
theorem exists_disjoint_homotopic_interior_circle_embeddings
    {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (U : Opens M) (E : (B × Set.Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : J.boundary M ⊆ U)
    (hPositive : ∀ b t, 0 < t.val → (E (b, t)).val ∈ J.interior M)
    (hDim : 2 < finrank ℝ D) (f : ι → C(Circle, M)) :
    ∃ g : ι → C(Circle, M), (∀ i, (f i).Homotopic (g i)) ∧
      (∀ i, ContMDiff (𝓡 1) J ∞ (g i)) ∧ (∀ i, Injective (g i)) ∧
      (∀ i z, Injective (mfderiv (𝓡 1) J (g i) z)) ∧
      (∀ i z, g i z ∈ J.interior M) ∧
      Pairwise (fun i j => Disjoint (range (g i)) (range (g j))) := by
  letI : MetricSpace ι := TopologicalSpace.metrizableSpaceMetric ι
  letI : ChartedSpace (Euc 0) ι := ChartedSpace.ofDiscreteTopology
  letI : IsManifold (𝓡 0) ∞ ι := IsManifold.of_discreteTopology ∞
  letI : ChartedSpace (Euc 0 × Euc 1) (ι × Circle) := prodChartedSpace (Euc 0) ι (Euc 1) Circle
  let S := (𝓡 0).prod (𝓡 1)
  have hS : 𝓘(ℝ, Euc 0 × Euc 1) = S := modelWithCornersSelf_prod
  letI : IsManifold 𝓘(ℝ, Euc 0 × Euc 1) ∞ (ι × Circle) := by
    rw [hS]
    exact IsManifold.prod ι Circle
  let L : (Euc 0 × Euc 1) ≃L[ℝ] Euc 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euc, finrank_prod])
  letI : ChartedSpace (Euc 1) (ι × Circle) := realLinearChartedSpace L
  letI : IsManifold (𝓡 1) ∞ (ι × Circle) := realLinearChartedSpace_isManifold L
  have hTo : ContMDiff 𝓘(ℝ, Euc 0 × Euc 1) (𝓡 1) ∞ (id : ι × Circle → ι × Circle) :=
    contMDiff_id_to_realLinearChartedSpace L
  let f' : C(ι × Circle, M) := ⟨fun z => f z.1 z.2, continuous_prod_of_discrete_left.mpr (fun i => (f i).continuous)⟩
  have hb : (J.interior M)ᶜ ⊆ U := (J.compl_interior (M := M)) ▸ hBoundary
  obtain ⟨t, ht, hInt⟩ := exists_homotopy_push_full_boundary_collar (J.interior M) U E hb hPositive
  letI : Nonempty (manifoldInteriorOpen J (M := M)) :=
    ⟨⟨t (Classical.choice inferInstance), hInt _⟩⟩
  have hD : 2 * finrank ℝ (Euc 1) < finrank ℝ D := by
    simpa only [Euc, finrank_euclideanSpace_fin, mul_one] using hDim
  obtain ⟨g, hg, hgEmb, hgImm, F, hInside⟩ :=
    exists_interior_immersed_embedding_homotopic (D := Euc 1) J (t.comp f') (fun x => hInt (f' x)) hD
  have hF : f'.Homotopic g := (by simpa using ht.comp (ContinuousMap.Homotopic.refl f') :
    f'.Homotopic (t.comp f')).trans ⟨F⟩
  let i (j : ι) : C(Circle, ι × Circle) := ⟨fun z => (j, z), continuous_const.prodMk continuous_id⟩
  have hiProd (j : ι) : ContMDiff (𝓡 1) 𝓘(ℝ, Euc 0 × Euc 1) ∞ (i j) := by
    rw [hS]
    exact contMDiff_const.prodMk contMDiff_id
  have hi (j : ι) : ContMDiff (𝓡 1) (𝓡 1) ∞ (i j) := hTo.comp (hiProd j)
  have hFrom : ContMDiff (𝓡 1) 𝓘(ℝ, Euc 0 × Euc 1) ∞ (id : ι × Circle → ι × Circle) :=
    contMDiff_id_from_realLinearChartedSpace L
  have hToInj (p : ι × Circle) : Injective (mfderiv 𝓘(ℝ, Euc 0 × Euc 1) (𝓡 1) (id : ι × Circle → ι × Circle) p) := by
    have h := mfderiv_comp p ((hFrom p).mdifferentiableAt (by simp)) ((hTo p).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, Euc 0 × Euc 1) 𝓘(ℝ, Euc 0 × Euc 1) (id : ι × Circle → ι × Circle) p =
      (mfderiv (𝓡 1) 𝓘(ℝ, Euc 0 × Euc 1) (id : ι × Circle → ι × Circle) p).comp
      (mfderiv 𝓘(ℝ, Euc 0 × Euc 1) (𝓡 1) (id : ι × Circle → ι × Circle) p) at h
    rw [mfderiv_id, mfderiv_id_from_realLinearChartedSpace L p] at h
    have hLeft : LeftInverse L.symm (mfderiv 𝓘(ℝ, Euc 0 × Euc 1) (𝓡 1) (id : ι × Circle → ι × Circle) p) :=
      fun v => DFunLike.congr_fun h.symm v
    exact hLeft.injective
  have hiImm (j : ι) (z : Circle) : Injective (mfderiv (𝓡 1) (𝓡 1) (i j) z) := by
    have hi₀ : Injective (mfderiv (𝓡 1) 𝓘(ℝ, Euc 0 × Euc 1) (i j) z) := by
      rw [hS]
      change Injective (mfderiv (𝓡 1) ((𝓡 0).prod (𝓡 1)) (fun z : Circle => (j, id z)) z)
      rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
      intro v w h
      exact congrArg Prod.snd h
    change Injective (mfderiv (𝓡 1) (𝓡 1) (id ∘ i j) z)
    rw [mfderiv_comp z ((hTo (i j z)).mdifferentiableAt (by simp)) ((hiProd j z).mdifferentiableAt (by simp))]
    exact (hToInj (i j z)).comp hi₀
  let out (j : ι) := g.comp (i j)
  refine ⟨out, fun j => hF.comp (ContinuousMap.Homotopic.refl (i j)), fun j => hg.comp (hi j),
    fun j => hgEmb.injective.comp (fun _ _ h => congrArg Prod.snd h), ?_, ?_, ?_⟩
  · intro j z
    change Injective (mfderiv (𝓡 1) J (g ∘ i j) z)
    rw [mfderiv_comp z ((hg (i j z)).mdifferentiableAt (by simp)) ((hi j z).mdifferentiableAt (by simp))]
    exact (hgImm (i j z)).comp (hiImm j z)
  · intro j z
    exact F.apply_one (i j z) ▸ hInside (1, i j z)
  · intro j k hjk
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hjk (congrArg Prod.fst (hgEmb.injective hw.symm))

end

end Uniruledness.AbelianCover

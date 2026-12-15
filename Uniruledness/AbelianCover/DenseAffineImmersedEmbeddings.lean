import Uniruledness.AbelianCover.ManifoldAffinePerturbationImmersion

/-! Avoiding both collisions and differential kernels gives a dense set
of parameters for which the perturbed map is an immersed embedding. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E D F X M : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [CompactSpace X] [SecondCountableTopology X]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]

local notation "P" => (V × ℝ) →L[ℝ] E

set_option maxHeartbeats 5900000 in
/-- When the target dimension exceeds twice the source dimension,
affine perturbations composed with a smooth submersion are immersed
embeddings for a dense set of parameters wherever the compositions
take place in the submersion domain. -/
theorem exists_dense_affine_immersed_embedding_parameters
    {U : Set E} (hU : IsOpen U) {h : X → E} {s : X → V} {r : E → M}
    (hh : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h)
    (hs : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ s)
    (hInj : Injective s) (hImm : ∀ x, Injective (mvfderiv 𝓘(ℝ, D) s x))
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (hDim : 2 * finrank ℝ D < finrank ℝ F) (hP : 0 < finrank ℝ P) :
    ∃ G : Set P, Dense G ∧ ∀ A ∈ G, (∀ x, affinePerturbedValue h s A x ∈ U) →
      ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (r ∘ affinePerturbedValue h s A) ∧
      IsClosedEmbedding (r ∘ affinePerturbedValue h s A) ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ affinePerturbedValue h s A) x) := by
  let C := affineCollisionParameters U h s r
  let Dg := affineChartDegeneracyParameters (D := D) (F := F) U h s r
  let S (x : X) := (extChartAt 𝓘(ℝ, D) x).source
  have hCover : (univ : Set X) ⊆ ⋃ x, S x :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  have hSopen (x : X) : IsOpen (S x) := by
    simpa only [S, extChartAt_source] using (chartAt D x).open_source
  have hComp : IsCompact (univ : Set X) := isCompact_univ
  obtain ⟨T, hT⟩ := hComp.elim_finite_subcover S hSopen hCover
  let Bad := C ∪ ⋃ x ∈ (T : Set X), Dg x
  have hBound : dimH Bad ≤ (finrank ℝ (P × (D × D)) - finrank ℝ F : ℕ) := by
    rw [show Bad = C ∪ ⋃ x ∈ (T : Set X), Dg x from rfl, dimH_union,
      dimH_bUnion T.finite_toSet.countable]
    exact max_le (dimH_affineCollisionParameters_le hU hh hs hInj hr hSub)
      (iSup_le fun x => iSup_le fun _ => dimH_affineChartDegeneracyParameters_le hU hh hs hImm hr hSub x)
  have hNat : finrank ℝ (P × (D × D)) - finrank ℝ F < finrank ℝ P := by
    rw [Module.finrank_prod, Module.finrank_prod]
    omega
  have hRank : dimH Bad < (finrank ℝ P : ENNReal) := hBound.trans_lt (Nat.cast_lt.mpr hNat)
  have hDense : Dense Badᶜ := dense_compl_of_dimH_lt_finrank (E := P) (s := Bad) hRank
  refine ⟨Badᶜ, hDense, ?_⟩
  intro A hA hRange
  let G := r ∘ affinePerturbedValue h s A
  have hQ : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ (affinePerturbedValue h s A) :=
    hh.add (A.contDiff.contMDiff.comp (hs.prodMk_space contMDiff_const))
  have hG : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ G :=
    fun x => ((hr _ (hRange x)).contMDiffAt (hU.mem_nhds (hRange x))).comp x (hQ x)
  refine ⟨hG, hG.continuous.isClosedEmbedding ?_, ?_⟩
  · intro x y hxy
    by_contra hne
    exact hA (Or.inl ⟨(A, x, y), ⟨hne, hRange x, hRange y, hxy⟩, rfl⟩)
  · intro x
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hT (mem_univ x))
    obtain ⟨hpT, hx⟩ := mem_iUnion.mp hp
    let c := extChartAt 𝓘(ℝ, D) p
    let t := c x
    have ht : t ∈ c.target := c.map_source hx
    have hcx : c.symm t = x := c.left_inv hx
    have hInv : (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) c.symm t).IsInvertible := by
      have h := isInvertible_mfderivWithin_extChartAt_symm ht
      simpa only [c, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using h
    obtain ⟨w, hw⟩ := hInv.surjective (show TangentSpace 𝓘(ℝ, D) (c.symm t) from v)
    have hw₀ : w ≠ 0 := fun h => hn (by rw [h, map_zero] at hw; exact hw.symm)
    have hc : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ c.symm t :=
      (contMDiffOn_extChartAt_symm p t ht).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ht)
    have hZero : mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (G ∘ c.symm) t w = 0 := by
      rw [mfderiv_comp t ((hG (c.symm t)).mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, hw]
      exact hcx.symm ▸ hv
    apply hA
    apply Or.inr
    refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hpT, ?_⟩⟩
    exact ⟨(A, t, w), ⟨ht, hw₀, hRange (c.symm t), hZero⟩, rfl⟩

end

end Uniruledness.AbelianCover

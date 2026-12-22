import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A regular zero set has Hausdorff dimension bounded by the dimension
of the derivative kernel. This gives a complementary dense set of
parameters when a zero condition has more equations than source dimensions. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The implicit function for a regular fiber parametrizes the part of
the fiber in some neighborhood by a Lipschitz function on the kernel. -/
theorem exists_lipschitz_parametrization_of_regular_fiber
    {f : E → F} {D : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f D x) (hD : D.range = ⊤) :
    ∃ V ∈ 𝓝 x, ∃ (r : D.ker → E) (U : Set D.ker) (K : NNReal),
      LipschitzOnWith K r U ∧ V ∩ f ⁻¹' {f x} ⊆ r '' U := by
  let r := hf.implicitFunction f D hD (f x)
  let ph := hf.implicitToOpenPartialHomeomorph f D hD
  have hLocal := hf.eq_implicitFunction hD
  obtain ⟨K, U, hU, hL⟩ := (hf.to_implicitFunction hD).exists_lipschitzOnWith
  have hAt := (ph.continuousAt (hf.mem_implicitToOpenPartialHomeomorph_source hD)).snd
  have h0 : (ph x).2 = 0 := by simp [ph]
  have hU' : ∀ᶠ y in 𝓝 x, (ph y).2 ∈ U := hAt (by change U ∈ 𝓝 (ph x).2; rwa [h0])
  have hV : {y | (ph y).2 ∈ U ∧ hf.implicitFunction f D hD (f y) (ph y).2 = y} ∈ 𝓝 x :=
    hU'.and hLocal
  refine ⟨_, hV, r, U, K, hL, ?_⟩
  intro y hy
  have hyf : f y = f x := hy.2
  refine ⟨(ph y).2, hy.1.1, ?_⟩
  change hf.implicitFunction f D hD (f x) (ph y).2 = y
  rw [← hyf]
  exact hy.1.2

/-- A uniform local bound on the dimension of the image extends to
the full image using a countable neighborhood cover. -/
theorem dimH_image_le_of_local_bound
    {A B : Type*} [TopologicalSpace A] [HereditarilyLindelofSpace A]
    [EMetricSpace B] {p : A → B} {S : Set A} {d : ENNReal}
    (hLocal : ∀ x ∈ S, ∃ V ∈ 𝓝 x, dimH (p '' (S ∩ V)) ≤ d) :
    dimH (p '' S) ≤ d := by
  choose V hV hDim using hLocal
  obtain ⟨T, hT, hCov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover'
    V hV
  have hSub : p '' S ⊆ ⋃ x ∈ T, p '' (S ∩ V x x.2) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hCov hx)
    obtain ⟨hyT, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyT, ⟨x, ⟨hx, hxy⟩, rfl⟩⟩⟩
  exact (dimH_mono hSub).trans (by rw [dimH_bUnion hT]; exact iSup_le fun x => iSup_le fun _ => hDim x x.2)

/-- A subset of a regular zero set has dimension at most the dimension
of the domain minus the dimension of the equation space. -/
theorem dimH_le_finrank_sub_of_regular_zeros
    {f : E → F} {S : Set E} (hZero : ∀ x ∈ S, f x = 0)
    (hReg : ∀ x ∈ S, ∃ D : E →L[ℝ] F, HasStrictFDerivAt f D x ∧ D.range = ⊤) :
    dimH S ≤ (finrank ℝ E - finrank ℝ F : ℕ) := by
  rw [← image_id S]
  apply dimH_image_le_of_local_bound
  intro x hx
  obtain ⟨D, hD, hRank⟩ := hReg x hx
  obtain ⟨V, hV, r, U, K, hL, hT⟩ :=
    exists_lipschitz_parametrization_of_regular_fiber hD hRank
  have hKer : finrank ℝ D.ker = finrank ℝ E - finrank ℝ F := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ D.range + finrank ℝ D.ker = finrank ℝ E at h
    rw [hRank, finrank_top] at h
    omega
  refine ⟨V, hV, ?_⟩
  rw [image_id]
  calc
    dimH (S ∩ V) ≤ dimH (r '' U) :=
      dimH_mono fun y hy => hT ⟨hy.2, mem_singleton_iff.mpr ((hZero y hy.1).trans (hZero x hx).symm)⟩
    _ ≤ dimH U := hL.dimH_image_le
    _ ≤ dimH (univ : Set D.ker) := dimH_mono (subset_univ _)
    _ = _ := by rw [Real.dimH_univ_eq_finrank, hKer]

variable {P X : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A finite-dimensional family of regular zero conditions with more
equations than auxiliary variables can be avoided on a dense set of
parameters. -/
theorem dense_avoiding_regular_zero_parameters
    {f : P × X → F} {S : Set (P × X)} (hZero : ∀ x ∈ S, f x = 0)
    (hReg : ∀ x ∈ S, ∃ D : (P × X) →L[ℝ] F, HasStrictFDerivAt f D x ∧ D.range = ⊤)
    (hDim : finrank ℝ X < finrank ℝ F) (hP : 0 < finrank ℝ P) :
    Dense (Prod.fst '' S)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  apply (LipschitzWith.prod_fst.dimH_image_le S).trans_lt
  apply (dimH_le_finrank_sub_of_regular_zeros hZero hReg).trans_lt
  rw [Module.finrank_prod, Nat.cast_lt]
  omega

/-- The Hausdorff dimension bound for bad parameters applies to zero
conditions expressed in local coordinates near each bad point. -/
theorem dimH_badParameters_le_of_locally_regular_zeros
    {A : Type*} [TopologicalSpace A] [SecondCountableTopology A] {S : Set (P × A)}
    (hLocal : ∀ z ∈ S, ∃ (c : A → X) (f : P × X → F) (D : (P × X) →L[ℝ] F),
      ContinuousAt c z.2 ∧ HasStrictFDerivAt f D (z.1, c z.2) ∧ D.range = ⊤ ∧
      f (z.1, c z.2) = 0 ∧ ∀ᶠ y in 𝓝 z, y ∈ S → f (y.1, c y.2) = 0) :
    dimH (Prod.fst '' S) ≤ (finrank ℝ (P × X) - finrank ℝ F : ℕ) := by
  apply dimH_image_le_of_local_bound
  intro z hz
  obtain ⟨c, f, D, hc, hf, hRank, hZero, hEv⟩ := hLocal z hz
  obtain ⟨V, hV, r, U, K, hL, hT⟩ :=
    exists_lipschitz_parametrization_of_regular_fiber hf hRank
  let C : P × A → P × X := fun y => (y.1, c y.2)
  have hC : ContinuousAt C z := continuousAt_fst.prodMk (hc.comp continuousAt_snd)
  have hCV : ∀ᶠ y in 𝓝 z, C y ∈ V := hC hV
  have hN : {y | C y ∈ V ∧ (y ∈ S → f (C y) = 0)} ∈ 𝓝 z := hCV.and hEv
  have hKer : finrank ℝ D.ker = finrank ℝ (P × X) - finrank ℝ F := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ D.range + finrank ℝ D.ker = finrank ℝ (P × X) at h
    rw [hRank, finrank_top] at h
    omega
  refine ⟨_, hN, ?_⟩
  calc
    dimH (Prod.fst '' (S ∩ {y | C y ∈ V ∧ (y ∈ S → f (C y) = 0)})) ≤
        dimH ((Prod.fst ∘ r) '' U) := by
      apply dimH_mono
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, hu, he⟩ := hT ⟨hy.2.1, mem_singleton_iff.mpr ((hy.2.2 hy.1).trans hZero.symm)⟩
      exact ⟨u, hu, congrArg Prod.fst he⟩
    _ ≤ dimH (r '' U) := by
      rw [image_comp]
      exact LipschitzWith.prod_fst.dimH_image_le _
    _ ≤ dimH U := hL.dimH_image_le
    _ ≤ dimH (univ : Set D.ker) := dimH_mono (subset_univ _)
    _ = _ := by rw [Real.dimH_univ_eq_finrank, hKer]

/-- The parameter avoidance bound also applies to zero conditions
expressed separately in local coordinates near each bad point. -/
theorem dense_avoiding_locally_regular_zero_parameters
    {A : Type*} [TopologicalSpace A] [SecondCountableTopology A] {S : Set (P × A)}
    (hLocal : ∀ z ∈ S, ∃ (c : A → X) (f : P × X → F) (D : (P × X) →L[ℝ] F),
      ContinuousAt c z.2 ∧ HasStrictFDerivAt f D (z.1, c z.2) ∧ D.range = ⊤ ∧
      f (z.1, c z.2) = 0 ∧ ∀ᶠ y in 𝓝 z, y ∈ S → f (y.1, c y.2) = 0)
    (hDim : finrank ℝ X < finrank ℝ F) (hP : 0 < finrank ℝ P) :
    Dense (Prod.fst '' S)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  apply (dimH_badParameters_le_of_locally_regular_zeros hLocal).trans_lt
  rw [Module.finrank_prod, Nat.cast_lt]
  omega

end

end Uniruledness.AbelianCover

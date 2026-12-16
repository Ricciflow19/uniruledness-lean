import Uniruledness.AbelianCover.ManifoldRegularHeightChart
import Uniruledness.AbelianCover.MorseBirthInSeparableRegularChart
import Uniruledness.AbelianCover.SeparableHeightProfileCoordinates

/-! A prescribed transverse quadratic signature can be
introduced by a cubic birth near any regular point. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M E V : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M]

private abbrev J (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ
private abbrev P (E V : Type) := ℝ × (E × V)

set_option maxHeartbeats 4800000 in
/-- Center regular coordinates at a given point and add a
transverse quadratic form by a smooth height shear. -/
theorem exists_separable_regular_height_chart_at
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    {p : M} (hp : mfderiv (J (I → ℝ)) R f p ≠ 0)
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) {d : ℕ}
    (hd : Fintype.card I = d + 1) (hDim : finrank ℝ E + finrank ℝ V = d) :
    ∃ T : OpenPartialHomeomorph (P E V) M, (0 : P E V) ∈ T.source ∧ T 0 = p ∧
      T.target ⊆ O ∧
      ContMDiffOn (J (P E V)) (J (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (J (I → ℝ)) (J (P E V)) ∞ T.symm T.target ∧
      ∀ z ∈ T.source, f (T z) = f p + z.1 + quadraticMorseFunction z.2 := by
  obtain ⟨e₀, hp₀, hVal, hSm, hInv, hHeight⟩ := exists_manifoldRegularHeightChart f p hf hp hd
  let e := e₀.restrOpen O hO
  have hESm : ContMDiffOn (J (I → ℝ)) (J (ℝ × (Fin d → ℝ))) ∞ e e.source :=
    hSm.mono inter_subset_left
  have hEInv : ContMDiffOn (J (ℝ × (Fin d → ℝ))) (J (I → ℝ)) ∞ e.symm e.target :=
    hInv.mono inter_subset_left
  have hep : p ∈ e.source := ⟨hp₀, hpO⟩
  have hDim' : finrank ℝ (E × V) = finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_prod, hDim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨G⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hDim'
  let B := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr G
  let B' := B.toHomeomorph.toOpenPartialHomeomorph
  let T₀ := B'.trans e.symm
  have hT₀ : ContMDiffOn (J (P E V)) (J (I → ℝ)) ∞ T₀ T₀.source :=
    hEInv.comp B.contDiff.contMDiff.contMDiffOn inter_subset_right
  have hT₀i : ContMDiffOn (J (I → ℝ)) (J (P E V)) ∞ T₀.symm T₀.target :=
    B.symm.contDiff.contMDiff.comp_contMDiffOn (hESm.mono inter_subset_left)
  have hTarget₀ : T₀.target ⊆ O := fun _ hz => hz.1.2
  have hHeight₀ (z : P E V) (hz : z ∈ T₀.source) : f (T₀ z) = z.1 := by
    have he := hHeight _ (e.map_target hz.2).1
    change (e (e.symm (B z))).1 = f (e.symm (B z)) at he
    have hZ : B z ∈ e.target := hz.2
    rw [e.right_inv hZ] at he
    exact he.symm
  let A := (Homeomorph.addLeft (f p)).toOpenPartialHomeomorph
  have hA : ContDiffOn ℝ ∞ A A.source := (contDiff_const.add contDiff_id).contDiffOn
  have hAi : ContDiffOn ℝ ∞ A.symm A.target := by
    change ContDiffOn ℝ ∞ (fun x : ℝ => -f p + x) univ
    exact (contDiff_const.add contDiff_id).contDiffOn
  have hQ : ContDiff ℝ ∞ (quadraticMorseFunction (E := E) (V := V)) :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  obtain ⟨T, hTS, hT, hTi, hValT, hTHeight⟩ :=
    exists_separable_height_profile_coordinates f T₀ hT₀ hT₀i hHeight₀ A hA hAi quadraticMorseFunction hQ
  have hShear : (A (0 : ℝ) + quadraticMorseFunction (0 : E × V), (0 : E × V)) = (f p, 0) := by
    change (f p + 0 + quadraticMorseFunction (0 : E × V), _) = _
    simp [quadraticMorseFunction]
  have hB : B (f p, 0) = (f p, 0) := by simp [B]
  have hIn : (f p, (0 : E × V)) ∈ T₀.source := by
    refine ⟨mem_univ _, ?_⟩
    change B (f p, 0) ∈ e.target
    rw [hB, ← show e p = (f p, 0) from hVal]
    exact e.map_source hep
  have hz : (0 : P E V) ∈ T.source := by
    rw [hTS]
    exact ⟨mem_univ _, hShear.symm ▸ hIn⟩
  have hTp : T 0 = p := by
    rw [hValT]
    change T₀ (A 0 + quadraticMorseFunction (0 : E × V), 0) = p
    rw [hShear]
    change e.symm (B (f p, 0)) = p
    rw [hB, ← show e p = (f p, 0) from hVal, e.left_inv hep]
  have hTarget : T.target ⊆ O := by
    intro x hx
    let z := T.symm x
    have hzT : z ∈ T.source := T.map_target hx
    have hZ : (A z.1 + quadraticMorseFunction z.2, z.2) ∈ T₀.source :=
      (show z ∈ {w | w.1 ∈ A.source ∧ (A w.1 + quadraticMorseFunction w.2, w.2) ∈ T₀.source}
        from hTS ▸ hzT).2
    have he : T₀ (A z.1 + quadraticMorseFunction z.2, z.2) = x :=
      (hValT z).symm.trans (T.right_inv hx)
    exact he ▸ hTarget₀ (T₀.map_source hZ)
  exact ⟨T, hz, hTp, hTarget, hT, hTi, hTHeight⟩

set_option maxHeartbeats 5300000 in
/-- A supported cubic birth near a regular point has
ordered critical values and the cubic germs giving
the two consecutive transverse signatures. -/
theorem exists_cubic_birth_at_regular_point
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p : M} (hp : mfderiv (J (I → ℝ)) R f p ≠ 0)
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) {a b : ℝ} (hpHeight : f p ∈ Ioo a b)
    {d : ℕ} (hd : Fintype.card I = d + 1) (hDim : finrank ℝ E + finrank ℝ V = d) :
    ∃ (g : M → ℝ) (K : Set M) (x y : M) (T : OpenPartialHomeomorph (P E V) M) (τ : ℝ),
      0 < τ ∧ ContMDiff (J (I → ℝ)) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      IsCompact K ∧ K ⊆ O ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b) ∧
      ContMDiffOn (J (P E V)) (J (I → ℝ)) ∞ T T.source ∧
      ContMDiffOn (J (I → ℝ)) (J (P E V)) ∞ T.symm T.target ∧
      (Real.sqrt τ, (0 : E × V)) ∈ T.source ∧ (-Real.sqrt τ, (0 : E × V)) ∈ T.source ∧
      T (Real.sqrt τ, 0) = x ∧ T (-Real.sqrt τ, 0) = y ∧ x ∈ K ∧ y ∈ K ∧ g x < g y ∧
      {q | mfderiv (J (I → ℝ)) R g q = 0} = {q | mfderiv (J (I → ℝ)) R f q = 0} ∪ {x, y} ∧
      (∀ t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ), g ∘ T =ᶠ[𝓝 (t, (0 : E × V))]
        fun z => f p + z.1^3 / 3 - τ * z.1 + quadraticMorseFunction z.2) := by
  obtain ⟨T, hz, _, hSub, hT, hTi, hHeight⟩ := exists_separable_regular_height_chart_at f hf hp hO hpO hd hDim
  obtain ⟨g, K, τ, hτ, hg, hK, hKT, hEq, hFK, hGK, hX, hY, hxK, hyK, hCrit, hGerm⟩ :=
    exists_birth_in_separable_regular_height_chart f hf T hT hTi hz hpHeight hHeight
  have hCg (l u : ℝ) : IsCompact (g ⁻¹' Icc l u) := by
    apply (hK.union (hCompact l u)).of_isClosed_subset (isClosed_Icc.preimage hg.continuous)
    intro z hz
    by_cases h : z ∈ K
    · exact Or.inl h
    · right
      change f z ∈ Icc l u
      rw [← hEq h]
      exact hz
  have hOrder : g (T (Real.sqrt τ, 0)) < g (T (-Real.sqrt τ, 0)) := by
    have h₁ : g (T (Real.sqrt τ, 0)) = f p + (Real.sqrt τ)^3 / 3 - τ * Real.sqrt τ := by
      simpa [Function.comp_apply, quadraticMorseFunction] using (hGerm _ (Or.inl rfl)).eq_of_nhds
    have h₂ : g (T (-Real.sqrt τ, 0)) = f p + (-Real.sqrt τ)^3 / 3 - τ * -Real.sqrt τ := by
      simpa [Function.comp_apply, quadraticMorseFunction] using (hGerm _ (Or.inr rfl)).eq_of_nhds
    have hPow : (Real.sqrt τ)^3 = τ * Real.sqrt τ := by rw [pow_succ, Real.sq_sqrt hτ.le]
    have hPos := mul_pos hτ (Real.sqrt_pos.mpr hτ)
    rw [h₁, h₂, neg_pow, hPow]
    linarith
  exact ⟨g, K, T (Real.sqrt τ, 0), T (-Real.sqrt τ, 0), T, τ, hτ, hg, hCg,
    hK, hKT.trans hSub, hEq, hFK, hGK, hT, hTi, hX, hY, rfl, rfl, hxK, hyK, hOrder, hCrit, hGerm⟩

end

end Uniruledness.AbelianCover

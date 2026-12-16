import Uniruledness.AbelianCover.ShortTimeFramedCoreTransport
import Uniruledness.AbelianCover.SmoothIsotopyOfHomotopicFramedCores
import Uniruledness.AbelianCover.FramedTubeOfOrientedEmbeddedCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! In an oriented compact level, a smooth circle isotopy gives
a diffeomorphism of the ambient manifold carrying its core. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance ambientDiffeomorphOfCircleIsotopyDim : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {M : Type} {r : ℕ}
  [TopologicalSpace M] [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r

set_option maxHeartbeats 5100000 in
/-- Short-time core motions give open equivalence classes of times.
Hence any two circles in a smooth isotopy are ambiently equivalent
by a diffeomorphism fixing a closed subset disjoint from the isotopy. -/
theorem exists_ambientDiffeomorph_of_smooth_circle_core_isotopy_fixing_closed
    (hr : 1 < r) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (g : ℝ × Circle → M) (hg : ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ g)
    (hInj : ∀ t : ℝ, Injective (fun z : Circle => g (t, z)))
    (hImm : ∀ t : ℝ, ∀ z : Circle,
      Injective (mfderiv (𝓡 1) (J (Euc (r + 1))) (fun w => g (t, w)) z))
    {Q : Set M} (hQ : IsClosed Q) (hAvoid : ∀ t z, g (t, z) ∉ Q)
    (s t : ℝ) :
    ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
      (∀ z : Circle, D (g (s, z)) = g (t, z)) ∧ ∀ x ∈ Q, D x = x := by
  have hLocal (a : ℝ) : ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ ∀ b ∈ U,
      ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
        (∀ z : Circle, D (g (a, z)) = g (b, z)) ∧ ∀ x ∈ Q, D x = x := by
    have ha : ContMDiff (𝓡 1) (J (Euc (r + 1))) ∞ (fun z : Circle => g (a, z)) :=
      hg.comp (contMDiff_const.prodMk contMDiff_id)
    let f : C(Circle, M) := ⟨fun z => g (a, z), ha.continuous⟩
    have hInside (z : Circle) : f z ∈ (J (Euc (r + 1))).interior M := by
      change extChartAt (J (Euc (r + 1))) (f z) (f z) ∈ _root_.interior (range (J (Euc (r + 1))))
      rw [ModelWithCorners.range_eq_univ, interior_univ]
      exact mem_univ _
    obtain ⟨R, hR, T, hSrc, hCore, hInt, hT, hTi⟩ :=
      exists_framed_tube_of_oriented_embedded_circle hr (J (Euc (r + 1))) hOrient f ha (hInj a) (hImm a) hInside
    let A : Framed (M := M) (r := r) :=
      { core := f, radius := R, radius_pos := hR, tube := T, tube_source := hSrc,
        tube_core := hCore, interior := hInt, smooth := hT, inv_smooth := hTi }
    obtain ⟨ε, hε, R', hR', _, hMove⟩ :=
      exists_ambientDiffeomorph_near_time_of_framed_core_isotopy_fixing_closed g hg hInj a A
        (fun _ => rfl) hQ (hAvoid a)
    refine ⟨Ioo (a - ε) (a + ε), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
    intro b hb
    obtain ⟨hB, D, hD, hFix⟩ := hMove b hb
    refine ⟨D, (fun z => ?_), hFix⟩
    have he := hD z 0 (by simpa using hR'.le)
    change D (T (z, 0)) =
      T ((T.symm (g (b, z))).1, (T.symm (g (b, z))).2 + 0) at he
    rw [hCore, add_zero, Prod.eta, T.right_inv (hB z)] at he
    exact he
  let S := {a : ℝ | ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
    (∀ z : Circle, D (g (s, z)) = g (a, z)) ∧ ∀ x ∈ Q, D x = x}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha => by
    obtain ⟨A, hA, hAFix⟩ := ha
    obtain ⟨U, hU, haU, hUMap⟩ := hLocal a
    apply mem_of_superset (hU.mem_nhds haU)
    intro b hb
    obtain ⟨B, hB, hBFix⟩ := hUMap b hb
    refine ⟨A.trans B, (fun z => ?_), fun x hx => (congrArg B (hAFix x hx)).trans (hBFix x hx)⟩
    change B (A (g (s, z))) = g (b, z)
    rw [hA, hB]
  have hC : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun a ha => by
    obtain ⟨U, hU, haU, hUMap⟩ := hLocal a
    apply mem_of_superset (hU.mem_nhds haU)
    intro b hb hS'
    obtain ⟨A, hA, hAFix⟩ := hS'
    obtain ⟨B, hB, hBFix⟩ := hUMap b hb
    apply ha
    refine ⟨A.trans B.symm, ?_, ?_⟩
    · intro z
      change B.symm (A (g (s, z))) = g (a, z)
      rw [hA, ← hB, B.symm_apply_apply]
    · intro x hx
      change B.symm (A x) = x
      apply B.injective
      change B (B.symm (A x)) = B x
      rw [B.apply_symm_apply, hAFix x hx, hBFix x hx]
  have hClosed : IsClosed S := isOpen_compl_iff.mp hC
  have hNon : S.Nonempty := ⟨s, Diffeomorph.refl _ _ ∞, fun _ => rfl, fun _ _ => rfl⟩
  have hAll := (show IsClopen S from ⟨hClosed, hS⟩).eq_univ hNon
  exact (show t ∈ S from hAll.symm ▸ mem_univ t)

/-- Short-time core motions give open equivalence classes of times.
Hence any two circles in a smooth isotopy are ambiently equivalent. -/
theorem exists_ambientDiffeomorph_of_smooth_circle_core_isotopy
    (hr : 1 < r) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (g : ℝ × Circle → M) (hg : ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ g)
    (hInj : ∀ t : ℝ, Injective (fun z : Circle => g (t, z)))
    (hImm : ∀ t : ℝ, ∀ z : Circle,
      Injective (mfderiv (𝓡 1) (J (Euc (r + 1))) (fun w => g (t, w)) z))
    (s t : ℝ) :
    ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M, ∀ z : Circle, D (g (s, z)) = g (t, z) := by
  obtain ⟨D, hD, _⟩ := exists_ambientDiffeomorph_of_smooth_circle_core_isotopy_fixing_closed hr
    hOrient g hg hInj hImm (Q := ∅) isClosed_empty (fun _ _ => notMem_empty _) s t
  exact ⟨D, hD⟩

/-- Disjoint framed circles in the same free homotopy class
have ambiently equivalent parametrized cores. -/
theorem exists_ambientDiffeomorph_of_homotopic_framed_cores
    (hr : 4 < r + 1) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (A B : Framed (M := M) (r := r)) (hDisj : Disjoint A.tube.target B.tube.target)
    (n₀ n₁ : Euc r) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    (hHom : A.core.Homotopic B.core) :
    ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M, ∀ z : Circle, D (A.core z) = B.core z := by
  obtain ⟨g, hg, hInj, hImm, h₀, h₁, _⟩ := exists_smooth_isotopy_of_homotopic_framed_cores (D := ℝ) (Y := ℝ) A B hDisj
    n₀ n₁ hn₀ hn₁ hHom (k := fun _ : ℝ => A.core 1) contMDiff_const hr (by simp; omega)
  obtain ⟨D, hD⟩ := exists_ambientDiffeomorph_of_smooth_circle_core_isotopy (by omega) hOrient
    g hg hInj hImm 0 1
  exact ⟨D, fun z => (congrArg D (h₀ z).symm).trans ((hD z).trans (h₁ z))⟩

set_option maxHeartbeats 5900000 in
/-- A closed obstacle contained in the image of a sufficiently
low-dimensional smooth map can be fixed on an entire neighborhood
during ambient transport of two homotopic framed cores. -/
theorem exists_ambientDiffeomorph_of_homotopic_framed_cores_fixing_neighborhood
    {D Y : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold (J D) ∞ Y] [SecondCountableTopology Y]
    (hr : 4 < r + 1) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (A B : Framed (M := M) (r := r)) (hDisj : Disjoint A.tube.target B.tube.target)
    (n₀ n₁ : Euc r) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    (hHom : A.core.Homotopic B.core)
    {k : Y → M} (hk : ContMDiff (J D) (J (Euc (r + 1))) ∞ k)
    (hObsDim : 2 + Module.finrank ℝ D < r + 1)
    {Q : Set M} (hQ : IsClosed Q) (hQk : Q ⊆ range k)
    (hA : ∀ z : Circle, A.core z ∉ Q) (hB : ∀ z : Circle, B.core z ∉ Q) :
    ∃ V : Set M, IsOpen V ∧ Q ⊆ V ∧
      ∃ C : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
        (∀ z : Circle, C (A.core z) = B.core z) ∧ EqOn C id V := by
  obtain ⟨g, hg, hInj, hImm, h₀, h₁, hAvoid⟩ :=
    exists_smooth_isotopy_of_homotopic_framed_cores A B hDisj n₀ n₁ hn₀ hn₁ hHom hk hr hObsDim
  let K := g '' (Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).image hg.continuous
  have hDisjoint : Disjoint K Q := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨t, z⟩, hz, rfl⟩ hG
    have ht : t ∈ Icc (0 : ℝ) 1 := hz.1
    by_cases hZero : t = 0
    · exact hA z ((h₀ z) ▸ (hZero ▸ hG))
    by_cases hOne : t = 1
    · exact hB z ((h₁ z) ▸ (hOne ▸ hG))
    exact hAvoid t ⟨lt_of_le_of_ne ht.1 (Ne.symm hZero), lt_of_le_of_ne ht.2 hOne⟩ z (hQk hG)
  obtain ⟨U, V, hU, hV, hKU, hQV, hUV⟩ := normal_separation hK.isClosed hQ hDisjoint
  let f (z : ℝ × Circle) := g (Real.smoothTransition z.1, z.2)
  have hf : ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ f :=
    hg.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hFRange (t : ℝ) (z : Circle) : f (t, z) ∈ U :=
    hKU ⟨(Real.smoothTransition t, z),
      ⟨⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, mem_univ _⟩, rfl⟩
  have hZ : IsClosed Uᶜ := hU.isClosed_compl
  obtain ⟨C, hC, hCFix⟩ := exists_ambientDiffeomorph_of_smooth_circle_core_isotopy_fixing_closed
    (by omega) hOrient f hf (fun t => hInj (Real.smoothTransition t)) (fun t => hImm (Real.smoothTransition t))
    hZ (fun t z => not_not.mpr (hFRange t z)) 0 1
  refine ⟨V, hV, hQV, C, ?_, fun x hx => hCFix x (fun hu => Set.disjoint_left.mp hUV hu hx)⟩
  intro z
  have hf₀ : f (0, z) = A.core z := by
    change g (Real.smoothTransition 0, z) = _
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, h₀]
  have hf₁ : f (1, z) = B.core z := by
    change g (Real.smoothTransition 1, z) = _
    rw [Real.smoothTransition.one_of_one_le le_rfl, h₁]
  exact (congrArg C hf₀.symm).trans ((hC z).trans hf₁)

end

end Uniruledness.AbelianCover

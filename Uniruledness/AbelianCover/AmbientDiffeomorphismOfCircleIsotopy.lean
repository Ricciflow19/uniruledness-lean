import Uniruledness.AbelianCover.ShortTimeFramedCoreTransport
import Uniruledness.AbelianCover.SmoothIsotopyOfHomotopicFramedCores
import Uniruledness.AbelianCover.FramedTubeOfOrientedEmbeddedCircle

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
Hence any two circles in a smooth isotopy are ambiently equivalent. -/
theorem exists_ambientDiffeomorph_of_smooth_circle_core_isotopy
    (hr : 1 < r) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    (g : ℝ × Circle → M) (hg : ContMDiff ((J ℝ).prod (𝓡 1)) (J (Euc (r + 1))) ∞ g)
    (hInj : ∀ t : ℝ, Injective (fun z : Circle => g (t, z)))
    (hImm : ∀ t : ℝ, ∀ z : Circle,
      Injective (mfderiv (𝓡 1) (J (Euc (r + 1))) (fun w => g (t, w)) z))
    (s t : ℝ) :
    ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M, ∀ z : Circle, D (g (s, z)) = g (t, z) := by
  have hLocal (a : ℝ) : ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ ∀ b ∈ U,
      ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M, ∀ z : Circle, D (g (a, z)) = g (b, z) := by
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
      exists_ambientDiffeomorph_near_time_of_framed_core_isotopy g hg hInj a A (fun _ => rfl)
    refine ⟨Ioo (a - ε) (a + ε), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
    intro b hb
    obtain ⟨hB, D, hD⟩ := hMove b hb
    refine ⟨D, fun z => ?_⟩
    have he := hD z 0 (by simpa using hR'.le)
    change D (T (z, 0)) =
      T ((T.symm (g (b, z))).1, (T.symm (g (b, z))).2 + 0) at he
    rw [hCore, add_zero, Prod.eta, T.right_inv (hB z)] at he
    exact he
  let S := {a : ℝ | ∃ D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M,
    ∀ z : Circle, D (g (s, z)) = g (a, z)}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha => by
    obtain ⟨A, hA⟩ := ha
    obtain ⟨U, hU, haU, hUMap⟩ := hLocal a
    apply mem_of_superset (hU.mem_nhds haU)
    intro b hb
    obtain ⟨B, hB⟩ := hUMap b hb
    refine ⟨A.trans B, fun z => ?_⟩
    change B (A (g (s, z))) = g (b, z)
    rw [hA, hB]
  have hC : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun a ha => by
    obtain ⟨U, hU, haU, hUMap⟩ := hLocal a
    apply mem_of_superset (hU.mem_nhds haU)
    intro b hb hS'
    obtain ⟨A, hA⟩ := hS'
    obtain ⟨B, hB⟩ := hUMap b hb
    apply ha
    refine ⟨A.trans B.symm, fun z => ?_⟩
    change B.symm (A (g (s, z))) = g (a, z)
    rw [hA, ← hB, B.symm_apply_apply]
  have hClosed : IsClosed S := isOpen_compl_iff.mp hC
  have hNon : S.Nonempty := ⟨s, Diffeomorph.refl _ _ ∞, fun _ => rfl⟩
  have hAll := (show IsClopen S from ⟨hClosed, hS⟩).eq_univ hNon
  exact (show t ∈ S from hAll.symm ▸ mem_univ t)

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

end

end Uniruledness.AbelianCover

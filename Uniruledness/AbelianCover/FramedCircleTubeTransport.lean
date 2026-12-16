import Uniruledness.AbelianCover.AmbientDiffeomorphismOfCircleIsotopy

/-! Transport a framing by an ambient core diffeomorphism, with
the same disk coordinates on the transported tube. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

local instance framedCircleTubeTransportDim : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {M : Type} {r : ℕ}
  [TopologicalSpace M] [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (r + 1))) M r

/-- Transport the tube and its actual zero section along an ambient
diffeomorphism. The radius and every normal coordinate are retained. -/
def FramedInteriorCircleTube.map_to_diffeomorph
    {N : Type} [TopologicalSpace N] [ChartedSpace (Euc (r + 1)) N]
    (A : Framed (M := M) (r := r))
    (D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ N) :
    Framed (M := N) (r := r) := by
  let T := D.toHomeomorph.toOpenPartialHomeomorph
  let U := A.tube.trans T
  have hU : U.source = A.tube.source := by
    change (A.tube.trans T).source = _
    rw [OpenPartialHomeomorph.trans_source]
    simp [T]
  have hUT (y : N) (hy : y ∈ U.target) : D.symm y ∈ A.tube.target := by
    have h := U.map_target hy
    have hs : U.symm y ∈ A.tube.source := hU ▸ h
    have he : D.symm y = A.tube (U.symm y) := by
      have h' : D (A.tube (U.symm y)) = y := U.right_inv hy
      exact (congrArg D.symm h').symm.trans (D.symm_apply_apply (A.tube (U.symm y)))
    exact he.symm ▸ A.tube.map_source hs
  refine {
    core := ⟨D ∘ A.core, D.continuous.comp A.core.continuous⟩
    radius := A.radius
    radius_pos := A.radius_pos
    tube := U
    tube_source := hU.trans A.tube_source
    tube_core := fun z => congrArg D (A.tube_core z)
    interior := ?_
    smooth := ?_
    inv_smooth := ?_ }
  · intro y hy
    have hy' : (J (Euc (r + 1))).IsInteriorPoint (D.symm y) := A.interior (hUT y hy)
    have hz := ((D.isLocalDiffeomorph (D.symm y)).isInteriorPoint_iff (by simp)).mp hy'
    rw [D.apply_symm_apply] at hz
    exact hz
  · change ContMDiffOn ((𝓡 1).prod (J (Euc r))) (J (Euc (r + 1))) ∞ (D ∘ A.tube) U.source
    rw [hU]
    exact D.contMDiff.comp_contMDiffOn A.smooth
  · change ContMDiffOn (J (Euc (r + 1))) ((𝓡 1).prod (J (Euc r))) ∞ (A.tube.symm ∘ D.symm) U.target
    exact A.inv_smooth.comp D.symm.contMDiff.contMDiffOn hUT

/-- Transport the coordinates of a framed tube along an ambient
self-diffeomorphism. -/
def FramedInteriorCircleTube.map_diffeomorph
    (A : Framed (M := M) (r := r))
    (D : M ≃ₘ^∞⟮J (Euc (r + 1)), J (Euc (r + 1))⟯ M) :
    Framed (M := M) (r := r) :=
  A.map_to_diffeomorph D

/-- Select the framing of the new core by transporting the original
one. The same ambient diffeomorphism fixes a neighborhood of the
closed obstacle and aligns the two tubes in their full coordinates. -/
theorem exists_aligned_framing_of_homotopic_framed_cores_fixing_neighborhood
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
      ∃ B' : Framed (M := M) (r := r), EqOn C id V ∧ B'.core = B.core ∧ B'.radius = A.radius ∧
        ∀ z v, C (A.tube (z, v)) = B'.tube (z, v) := by
  obtain ⟨V, hV, hQV, C, hC, hFix⟩ :=
    exists_ambientDiffeomorph_of_homotopic_framed_cores_fixing_neighborhood hr hOrient
      A B hDisj n₀ n₁ hn₀ hn₁ hHom hk hObsDim hQ hQk hA hB
  refine ⟨V, hV, hQV, C, A.map_diffeomorph C, hFix, ContinuousMap.ext hC, rfl, fun _ _ => rfl⟩

end

end Uniruledness.AbelianCover

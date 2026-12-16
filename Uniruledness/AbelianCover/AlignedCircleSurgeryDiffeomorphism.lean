import Uniruledness.AbelianCover.AlignedFramedSurgeryDiffeomorphism
import Uniruledness.AbelianCover.FramedCircleTubeTransport

/-! Compare circle surgeries after expressing the ambient Euclidean
model in the product coordinates of the replacement handle. -/

namespace Uniruledness.AbelianCover

open Metric Module Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

local instance alignedCircleSurgeryDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev HandleModel (n : ℕ) := ℂ × Euc n
private abbrev CrossSection (n : ℕ) := sphere (0 : Euc (n + 1)) 1

private def circleSurgeryHandleCoordinates (n : ℕ) : Euc (n + 2) ≃L[ℝ] HandleModel n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Euc, HandleModel, finrank_prod, Complex.finrank_real_complex]
    omega)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (J (Euc (n + 2))) ∞ M]

private abbrev Framed := FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1)

/-- Two framed circle surgeries compared by a diffeomorphism
that extends the given exterior map and fixes the replacement cap. -/
def FramedCircleSurgeryComparison
    (A B : Framed (M := M) (n := n))
    (C : M ≃ₘ^∞⟮J (Euc (n + 2)), J (Euc (n + 2))⟯ M) (a b : ℝ) : Prop :=
    ∃ (ρ₀ : M → ℝ) (hρ₀ : Continuous ρ₀) (ρ₁ : M → ℝ) (hρ₁ : Continuous ρ₁),
      let U₀ : Opens M := ⟨{x | a < ρ₀ x}, isOpen_lt continuous_const hρ₀⟩
      let U₁ : Opens M := ⟨{x | a < ρ₁ x}, isOpen_lt continuous_const hρ₁⟩
      let D : Opens (ℂ × CrossSection n) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
      ∃ (e₀ : OpenPartialHomeomorph U₀ D) (e₁ : OpenPartialHomeomorph U₁ D),
        e₀.source = {x | ρ₀ x.1 < b} ∧ e₁.source = {x | ρ₁ x.1 < b} ∧
        e₀.target = {y | a < ‖y.1.1‖} ∧ e₁.target = {y | a < ‖y.1.1‖} ∧
        ρ₀ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b) ∧
        ρ₁ ⁻¹' Iio b = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b) ∧
        (∀ x ∈ e₀.source, let z := A.tube.symm x.val;
          (e₀ x).val.1 = ρ₀ x.val • z.1.val ∧ (e₀ x).val.2.val = (ρ₀ x.val)⁻¹ • z.2) ∧
        (∀ x ∈ e₁.source, let z := B.tube.symm x.val;
          (e₁ x).val.1 = ρ₁ x.val • z.1.val ∧ (e₁ x).val.2.val = (ρ₁ x.val)⁻¹ • z.2) ∧
        letI := realLinearChartedSpace (M := M) (circleSurgeryHandleCoordinates n)
        letI : ChartedSpace (HandleModel n) D :=
          inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) D)
        letI := openOverlapChartedSpace (E := HandleModel n) e₀
        letI := openOverlapChartedSpace (E := HandleModel n) e₁
        CompactSpace (OpenOverlapGlue e₀) ∧ T2Space (OpenOverlapGlue e₀) ∧
        CompactSpace (OpenOverlapGlue e₁) ∧ T2Space (OpenOverlapGlue e₁) ∧
        IsManifold (J (HandleModel n)) ∞ (OpenOverlapGlue e₀) ∧
        IsManifold (J (HandleModel n)) ∞ (OpenOverlapGlue e₁) ∧
        ∃ C' : OpenOverlapGlue e₀ ≃ₘ^∞⟮J (HandleModel n), J (HandleModel n)⟯ OpenOverlapGlue e₁,
          (∀ x, ∃ y : U₁, y.val = C x.val ∧ C' (openOverlapGlueInl e₀ x) = openOverlapGlueInl e₁ y) ∧
          ∀ y, C' (openOverlapGlueInr e₀ y) = openOverlapGlueInr e₁ y

set_option maxHeartbeats 5200000 in
/-- Two aligned circle tubes give diffeomorphic surgery manifolds.
The product model on the handle is obtained by a fixed linear
change of the original Euclidean coordinates. -/
theorem exists_diffeomorphic_circle_surgeries_of_aligned_framings
    (A B : Framed (M := M) (n := n))
    (C : M ≃ₘ^∞⟮J (Euc (n + 2)), J (Euc (n + 2))⟯ M)
    (q₀ : CrossSection n) {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (hbA : b < A.radius) (hbB : b < B.radius)
    (hAlign : ∀ z v, ‖v‖ ≤ b → C (A.tube (z, v)) = B.tube (z, v)) :
    FramedCircleSurgeryComparison A B C a b := by
  let L := circleSurgeryHandleCoordinates n
  let := realLinearChartedSpace (M := M) L
  let : IsManifold (J (HandleModel n)) ∞ M := realLinearChartedSpace_isManifold (M := M) L
  let : Fact (finrank ℝ (Euc (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hTo : ContMDiff (J (Euc (n + 2))) (J (HandleModel n)) ∞ (id : M → M) :=
    contMDiff_id_to_realLinearChartedSpace L
  have hFrom : ContMDiff (J (HandleModel n)) (J (Euc (n + 2))) ∞ (id : M → M) :=
    contMDiff_id_from_realLinearChartedSpace L
  let C₀ : M ≃ₘ^∞⟮J (HandleModel n), J (HandleModel n)⟯ M :=
    { toEquiv := C.toEquiv
      contMDiff_toFun := hTo.comp (C.contMDiff.comp hFrom)
      contMDiff_invFun := hTo.comp (C.symm.contMDiff.comp hFrom) }
  obtain ⟨ρ₀, hρ₀, ρ₁, hρ₁, e₀, e₁, hS₀, hS₁, hT₀, hT₁, hB₀, hB₁, heF₀, heF₁,
    hC₀, hH₀, hC₁, hH₁, hM₀, hM₁, B', hB', C', hLeft, hRight⟩ :=
    exists_diffeomorphic_framed_surgeries_of_aligned_tubes (m := 1) (n := n)
      (1 : Circle) q₀ A.tube B.tube (hTo.comp_contMDiffOn A.smooth) (hTo.comp_contMDiffOn B.smooth)
      (A.inv_smooth.comp hFrom.contMDiffOn (fun _ h => h))
      (B.inv_smooth.comp hFrom.contMDiffOn (fun _ h => h))
      ha hac hcb hbA hbB A.tube_source B.tube_source C₀ hAlign
  exact ⟨ρ₀, hρ₀, ρ₁, hρ₁, e₀, e₁, hS₀, hS₁, hT₀, hT₁, hB₀, hB₁, heF₀, heF₁,
    hC₀, hH₀, hC₁, hH₁, hM₀, hM₁, C', fun x => ⟨B' x, hB' x, hLeft x⟩, hRight⟩

/-- Reframe a freely homotopic attaching circle so its surgery
is diffeomorphic to the original surgery, while fixing a
neighborhood of the other attaching circles in the exterior. -/
theorem exists_diffeomorphic_circle_surgeries_of_homotopic_framed_cores
    {D Y : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold (J D) ∞ Y] [SecondCountableTopology Y]
    (hn : 4 < n + 2) (hOrient : PositiveJacobianAtlas (J (Euc (n + 2))) M)
    (A B : Framed (M := M) (n := n)) (hDisj : Disjoint A.tube.target B.tube.target)
    (n₀ n₁ : Euc (n + 1)) (hn₀ : ‖n₀‖ = 1) (hn₁ : ‖n₁‖ = 1)
    (hHom : A.core.Homotopic B.core)
    {k : Y → M} (hk : ContMDiff (J D) (J (Euc (n + 2))) ∞ k)
    (hObsDim : 2 + finrank ℝ D < n + 2)
    {Q : Set M} (hQ : IsClosed Q) (hQk : Q ⊆ range k)
    (hA : ∀ z : Circle, A.core z ∉ Q) (hB : ∀ z : Circle, B.core z ∉ Q)
    (q₀ : CrossSection n) {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (hb : b < A.radius) :
    ∃ V : Set M, IsOpen V ∧ Q ⊆ V ∧
      ∃ C : M ≃ₘ^∞⟮J (Euc (n + 2)), J (Euc (n + 2))⟯ M,
      ∃ B' : Framed (M := M) (n := n), EqOn C id V ∧ B'.core = B.core ∧
        B'.radius = A.radius ∧ FramedCircleSurgeryComparison A B' C a b := by
  obtain ⟨V, hV, hQV, C, B', hFix, hCore, hRad, hAlign⟩ :=
    exists_aligned_framing_of_homotopic_framed_cores_fixing_neighborhood
      hn hOrient A B hDisj n₀ n₁ hn₀ hn₁ hHom hk hObsDim hQ hQk hA hB
  refine ⟨V, hV, hQV, C, B', hFix, hCore, hRad, ?_⟩
  exact exists_diffeomorphic_circle_surgeries_of_aligned_framings A B' C q₀ ha hac hcb hb
    (hRad.symm ▸ hb) (fun z v _ => hAlign z v)

end

end Uniruledness.AbelianCover

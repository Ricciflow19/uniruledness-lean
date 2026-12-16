import Uniruledness.AbelianCover.OrientedRegularLevelAtlas
import Uniruledness.AbelianCover.HeightChangeAtRegularLevels
import Uniruledness.AbelianCover.FramedSmoothBeltCircle
import Uniruledness.AbelianCover.DisjointFramedCircleTubes

/-! Keep the actual belt-crossing circle when replacing a sliced
atlas by an oriented sliced atlas and framing its core. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance framedBeltOnLevelDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℝ) M] [IsManifold (J (ι → ℝ)) ∞ M] [T2Space M]

set_option maxHeartbeats 7100000 in
/-- Orient the regular level and put the original crossing circle
in a framed tube. The actual belt and axis germ are retained. -/
theorem exists_framed_belt_on_oriented_regular_level
    (hOrient : PositiveJacobianAtlas (J (ι → ℝ)) M)
    (f : M → ℝ) {a : ℝ} {r : ℕ} (hr : 1 < r) (hDim : Fintype.card ι = (r + 1) + 1)
    (hf : ContMDiff (J (ι → ℝ)) (J ℝ) ∞ f)
    (hReg : ∀ x, f x = a → mfderiv (J (ι → ℝ)) (J ℝ) f x ≠ 0)
    (hComp : IsCompact {x | f x = a})
    (A : RegularLevelAtlas (I := ι) f a (r + 1))
    {axis : ℝ → {x // f x = a}} {belt : Set {x // f x = a}}
    (h : letI := A.chartedSpace
      HasSmoothCircleCrossingBelt (F := Fin (r + 1) → ℝ) axis belt) :
    ∃ B : RegularLevelAtlas (I := ι) f a (r + 1),
      letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
      PositiveJacobianAtlas (J (Euc (r + 1))) {x : M // f x = a} ∧
      ∃ T : FramedInteriorCircleTube (J (Euc (r + 1))) {x : M // f x = a} r,
        (∃ z : Circle, ∀ q : Circle, T.tube (q, 0) ∈ belt ↔ q = z) ∧
        ∃ (t₀ : ℝ) (θ : ℝ → ℝ), θ t₀ = 0 ∧ ContDiff ℝ ∞ θ ∧ 0 < deriv θ t₀ ∧
          (fun t => T.tube (Circle.exp (2 * Real.pi * t), 0)) =ᶠ[𝓝 t₀] axis ∘ θ := by
  obtain ⟨B, hB⟩ := exists_oriented_regularLevelAtlas hOrient f (by omega : 0 < r + 1) hDim hf hReg
  let S := {x : M // f x = a}
  let : CompactSpace S := isCompact_iff_compactSpace.mp hComp
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  let L := (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
  let := realLinearChartedSpace (M := S) L
  let : IsManifold (J (Euc (r + 1))) ∞ S := realLinearChartedSpace_isManifold (M := S) L
  have hPos : PositiveJacobianAtlas (J (Euc (r + 1))) S :=
    positiveJacobianAtlas_realLinearChartedSpace (M := S) hB L
  let D₁ := A.diffeomorphOfSameLevel B (fun _ => Iff.rfl)
  let D₂ : S ≃ₘ^∞⟮J (Fin (r + 1) → ℝ), J (Euc (r + 1))⟯ S := {
    toEquiv := Equiv.refl _
    contMDiff_toFun := contMDiff_id_to_realLinearChartedSpace L
    contMDiff_invFun := contMDiff_id_from_realLinearChartedSpace L }
  let D := @Diffeomorph.trans ℝ _ (Fin (r + 1) → ℝ) _ _ (Fin (r + 1) → ℝ) _ _ (Euc (r + 1)) _ _
    (Fin (r + 1) → ℝ) _ (Fin (r + 1) → ℝ) _ (Euc (r + 1)) _
    (J (Fin (r + 1) → ℝ)) (J (Fin (r + 1) → ℝ)) (J (Euc (r + 1)))
    S _ A.chartedSpace S _ B.chartedSpace S _ _ ∞ D₁ D₂
  have hD : ⇑D = (id : S → S) := funext fun x => Subtype.ext rfl
  have hNew := @HasSmoothCircleCrossingBelt.map_diffeomorph
    (Fin (r + 1) → ℝ) (Euc (r + 1)) S S _ _ _ _ _ A.chartedSpace _ _ A.isManifold _ axis belt h D
  simp only [hD, id_comp, image_id] at hNew
  obtain ⟨loop, hEmb, hSm, hImm, hUnique, t₀, θ, hZero, hθ, hDer, hAxis⟩ := hNew
  have hInside (z : Circle) : loop z ∈ (J (Euc (r + 1))).interior S := by
    change extChartAt (J (Euc (r + 1))) (loop z) (loop z) ∈
      _root_.interior (range (J (Euc (r + 1))))
    rw [ModelWithCorners.range_eq_univ, interior_univ]
    exact mem_univ _
  obtain ⟨R, hR, T, hSrc, hCore, hInt, hT, hTi⟩ :=
    exists_framed_tube_of_oriented_embedded_circle hr (J (Euc (r + 1))) hPos loop hSm hEmb.injective hImm hInside
  let F : FramedInteriorCircleTube (J (Euc (r + 1))) S r :=
    { core := loop, radius := R, radius_pos := hR, tube := T, tube_source := hSrc,
      tube_core := hCore, interior := hInt, smooth := hT, inv_smooth := hTi }
  obtain ⟨z, hz⟩ := hUnique
  refine ⟨B, hPos, F, ⟨z, fun q => ?_⟩, t₀, θ, hZero, hθ, hDer, ?_⟩
  · change T (q, 0) ∈ belt ↔ _
    rw [hCore]
    exact hz q
  · exact (Filter.EventuallyEq.of_eq
      (funext fun t => hCore (Circle.exp (2 * Real.pi * t)))).trans hAxis

end

end Uniruledness.AbelianCover

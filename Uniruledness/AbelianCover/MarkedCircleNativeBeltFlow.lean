import Uniruledness.AbelianCover.FramedCircleSurgeryNativeBeltFlow
import Uniruledness.AbelianCover.CircleSurgeryDualSphere
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism

/-! Identify the native circle-surgery trace with any exact
one-circle marked surgery cover, matching its actual belt. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1

variable {M Y Z : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (Euc 6) M] [ChartedSpace (Euc 6) Y] [ChartedSpace (Euc 6) Z]

set_option maxHeartbeats 6000000 in
/-- An exact diffeomorphic change of the outgoing marking
preserves its native marked belt flow. -/
theorem HasFramedCircleSurgeryNativeBeltFlow.map_outgoing_mark
    {τ a : ℝ} {belt : Belt → Y} {belt' : Belt → Z}
    (hTrace : HasFramedCircleSurgeryNativeBeltFlow (M := M) τ a Y belt)
    (D : Y ≃ₘ^∞⟮H, H⟯ Z) (hD : ∀ q, D (belt q) = belt' q) :
    HasFramedCircleSurgeryNativeBeltFlow (M := M) τ a Z belt' := by
  obtain ⟨W, tW, cW, mW, hHaus, hSigma, f, p, A, hf, hp, hCrit, hCompact, hPos, hModel,
    A₀, A₁, D₀, D₁, hBelt⟩ := hTrace
  let := tW
  let := cW
  let := mW
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  refine ⟨W, tW, cW, mW, hHaus, hSigma, f, p, A, hf, hp, hCrit, hCompact, hPos, hModel,
    A₀, A₁, D₀, D.symm.trans D₁, ?_⟩
  intro y
  have hy := hBelt (D.symm y)
  change Tendsto (fun t => A.flow ((D₁ (D.symm y)).val, t)) atBot (𝓝 p) ↔ _
  rw [hy]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, (hD q).symm.trans ((congrArg D hq).trans (D.apply_symm_apply y))⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, D.injective ((hD q).trans (hq.trans (D.apply_symm_apply y).symm))⟩

variable [CompactSpace M] [T2Space M] [IsManifold H ∞ M] [IsManifold H ∞ Y]

set_option maxHeartbeats 10000000 in
/-- A one-circle marked surgery cover is exactly the outgoing mark
of a native index-two trace, with the actual cap belt as its backward
limiting sphere. -/
theorem FramedCircleFamilySurgeryCover.exists_marked_native_belt_flow
    (T : FramedInteriorCircleTube H M 5) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc 5) b))
    (S : FramedCircleFamilySurgeryCover (fun _ : Unit => T) a b
      (circleFamilySurgeryExterior a (fun _ : Unit => hρ)) Y)
    (q₀ : Belt) {τ : ℝ} (hτ : 0 < τ) :
    HasFramedCircleSurgeryNativeBeltFlow (M := M) τ a Y (S.beltSphere (ha.trans hab) ()) := by
  let U := circleFamilySurgeryExterior a (fun _ : Unit => hρ)
  let U₀ : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let := circleSurgeryCapEuclideanChartedSpace 4 b
  let := circleSurgeryCap_isManifold 4 b
  obtain ⟨e, hES, hET, hSwap, _, hPolar, he, hei, _, _, _⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff T q₀ ha hab hb ρ hρ hRadius hBelow
  let := openOverlapChartedSpace (E := Euc 6) e
  have heGraph := framedCircleSurgery_overlap_iff_annulusRel T ha hb ρ hρ hRadius e hES hSwap hPolar
  have hTrace := exists_framedCircleSurgery_native_belt_flow T q₀ hτ ha hab hb
    ρ hρ hRadius hBelow e hES hET heGraph he hei
  have hU (x : M) : x ∈ U₀ ↔ x ∈ U := by
    change a < ρ x ↔ ∀ _ : Unit, a < ρ x
    exact ⟨fun h _ => h, fun h => h ()⟩
  let E := diffeomorphRestrictOpens (Diffeomorph.refl H M ∞) U₀ U (fun x => (hU x).symm)
  let f := S.exterior ∘ E
  have hF : IsLocalDiffeomorph H H ∞ f :=
    fun x => (E.isLocalDiffeomorph x).comp _ _ (S.exterior_local (E x))
  have hGraph (x : U₀) (y : circleSurgeryCap 4 b) :
      f x = S.cap () y ↔ x ∈ e.source ∧ e x = y :=
    (S.overlap () (E x) y).trans (heGraph x y).symm
  have hCover (y : Y) : y ∈ range f ∪ range (S.cap ()) := by
    rcases S.cover y with ⟨x, hx⟩ | h
    · obtain ⟨z, rfl⟩ := E.surjective x
      exact Or.inl ⟨z, hx⟩
    · obtain ⟨i, y', hy⟩ := mem_iUnion.mp h
      cases i
      exact Or.inr ⟨y', hy⟩
  obtain ⟨D, _, hCap⟩ := exists_openOverlapGlue_diffeomorph_of_open_cover e he hei
    f (S.cap ()) (S.exterior_injective.comp E.injective) (S.cap_injective ())
    hF (S.cap_local ()) hGraph hCover
  exact hTrace.map_outgoing_mark D (fun q => hCap ⟨(0, q), by simpa using ha.trans hab⟩)

end

end Uniruledness.AbelianCover

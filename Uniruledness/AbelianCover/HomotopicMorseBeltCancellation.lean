import Uniruledness.AbelianCover.ProperMorseAllFramingsIndexOneCancellation
import Uniruledness.AbelianCover.AmbientAlignmentOfArbitraryHomotopicFramedCores
import Uniruledness.AbelianCover.FramedCircleFamilyCoverTransport

/-! A framed circle freely homotopic to the actual index-one
belt-crossing core cancels that handle, independently of its framing
and the prescribed cutoff. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev S (n : ℕ) := J (Fin (n + 3) → ℝ)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev R := J ℝ

variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (Fin (n + 3) → ℝ) M] [IsManifold (S n) ∞ M]

/-- All framed attaching circles freely homotopic to the distinguished
belt-crossing core realize a surgery diffeomorphic to the lower level. -/
def HasHomotopicallyCancelingFramedCoreAtMarkedLevel (f : M → ℝ) (t₀ a : ℝ)
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2)) : Prop :=
  letI := A₀.chartedSpace
  letI := realLinearChartedSpace (M := {x // f x = t₀}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  ∃ B : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2),
    letI := B.chartedSpace
    let Mₐ := {x // f x = a}
    letI := realLinearChartedSpace (M := Mₐ) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
    PositiveJacobianAtlas (H n) Mₐ ∧
    ∃ T₀ : FramedInteriorCircleTube (H n) Mₐ (n + 1),
      ∀ (T : FramedInteriorCircleTube (H n) Mₐ (n + 1)), T.core.Homotopic T₀.core →
        ∀ (r s : ℝ), 0 < r → r < s → s < T.radius →
          ∀ (ρ : Mₐ → ℝ) (hρ : Continuous ρ),
            (∀ z v, ‖v‖ ≤ s → ρ (T.tube (z, v)) = ‖v‖) →
            ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) →
            Nonempty (FramedCircleFamilySurgeryCover (fun _ : Unit => T) r s
              (circleFamilySurgeryExterior r (fun _ : Unit => hρ)) {x // f x = t₀})

set_option maxHeartbeats 9000000 in
/-- Ambient isotopy of the parametrized cores transports any normal
framing to one cancelling the same actual index-one belt. -/
theorem HasUniversallyCancelingFramedCoreAtMarkedLevel.to_homotopically_canceling
    {f : M → ℝ} {t₀ a : ℝ} {A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2)}
    (hn : 3 ≤ n) (q : sphere (0 : Euc (n + 1)) 1)
    [CompactSpace {x : M // f x = a}]
    (h : HasUniversallyCancelingFramedCoreAtMarkedLevel f t₀ a A₀) :
    HasHomotopicallyCancelingFramedCoreAtMarkedLevel f t₀ a A₀ := by
  let := A₀.chartedSpace
  let := realLinearChartedSpace (M := {x // f x = t₀}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  obtain ⟨B, hOrient, T₀, hCancel⟩ := h
  let := B.chartedSpace
  let := B.isManifold
  let Y₀ := {x // f x = t₀}
  let Mₐ := {x // f x = a}
  let := realLinearChartedSpace (M := Mₐ) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let := realLinearChartedSpace_isManifold (M := Mₐ) (n := ∞) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  refine ⟨B, hOrient, T₀, fun T hHom r s hr hrs hs ρ hρ hRadius hBelow => ?_⟩
  obtain ⟨D, hD⟩ := exists_ambientDiffeomorph_of_arbitrary_homotopic_framed_cores
    (by omega : 4 < n + 1 + 1) hOrient T T₀ q hHom
  let T' := T.map_to_diffeomorph D
  have hCore : T'.core = T₀.core := ContinuousMap.ext hD
  let σ := ρ ∘ D.symm
  have hσ : Continuous σ := hρ.comp D.symm.continuous
  have hCoords (z : Circle × Euc (n + 1)) : D.symm (T'.tube z) = T.tube z := D.symm_apply_apply _
  have hRadius' (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ s) :
      σ (T'.tube (p, v)) = ‖v‖ := (congrArg ρ (hCoords (p, v))).trans (hRadius p v hv)
  have hBelow' : σ ⁻¹' Iio s = T'.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := hBelow ▸ (show D.symm y ∈ ρ ⁻¹' Iio s from hy)
      exact ⟨z, hz, D.symm.injective ((hCoords z).trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      change ρ (D.symm (T'.tube z)) < s
      rw [hCoords]
      exact show T.tube z ∈ ρ ⁻¹' Iio s from hBelow.symm ▸ mem_image_of_mem T.tube hz
  obtain ⟨C⟩ := hCancel T' hCore r s hr hrs hs σ hσ hRadius' hBelow'
  obtain ⟨C', _, _⟩ := exists_mapped_framed_circle_family_surgery_cover
    (fun _ : Unit => T') (fun _ : Unit => T) D (Diffeomorph.refl (H n) Y₀ ∞)
    (fun _ _ => rfl) (circleFamilySurgeryExterior r (fun _ : Unit => hσ))
    (circleFamilySurgeryExterior r (fun _ : Unit => hρ)) (fun x => by
      change (∀ _ : Unit, r < ρ (D.symm (D x))) ↔ ∀ _ : Unit, r < ρ x
      rw [D.symm_apply_apply]) C
  exact ⟨C'⟩

set_option maxHeartbeats 9000000 in
/-- At the last index-one crossing, the original lower mark is
recovered by surgery on any framed representative of the actual
belt-crossing free homotopy class. -/
theorem exists_homotopically_canceling_last_index_one
    (hn : 3 ≤ n) (q : sphere (0 : Euc (n + 1)) 1) (hOrient : PositiveJacobianAtlas (S n) M)
    (f : M → ℝ) (hf : ContMDiff (S n) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (S n) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (S n) R f x = 0})
    (hMorse : ∀ x, mfderiv (S n) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (n + 3)) f x) 0).det)
    (p : M) (hpCrit : mfderiv (S n) R f p = 0)
    (hIndex : morseCriticalIndex (I := Fin (n + 3)) f p = 1)
    {a t : ℝ} (hp : f p ∈ Ioo a t)
    (hLast : ∀ x, f x ∈ Ioc (f p) t → mfderiv (S n) R f x ≠ 0)
    (hPath : ∀ s ∈ Ioo a (f p), (∀ x, f x = s → mfderiv (S n) R f x ≠ 0) →
      PathConnectedSpace {x : M // f x = s}) :
    ∃ s ∈ Ioo a (f p),
      (∀ x, f x ∈ Icc s t → mfderiv (S n) R f x = 0 → x = p) ∧
      ∃ A₀ : RegularLevelAtlas (I := Fin (n + 3)) f s (n + 2),
        HasHomotopicallyCancelingFramedCoreAtMarkedLevel f s t A₀ := by
  have hComp : IsCompact {x | f x = t} := by
    simpa only [Icc_self, preimage_singleton] using hCompact t t
  let : CompactSpace {x : M // f x = t} := isCompact_iff_compactSpace.mp hComp
  obtain ⟨s, hs, hOnly, A₀, h⟩ := exists_all_framings_canceling_last_index_one (by omega : 2 ≤ n)
    hOrient f hf hCompact hFinite hDistinct hMorse p hpCrit hIndex hp hLast hPath
  exact ⟨s, hs, hOnly, A₀, h.to_homotopically_canceling hn q⟩

end

end Uniruledness.AbelianCover

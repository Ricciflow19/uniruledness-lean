import Uniruledness.AbelianCover.CylindricalTailDeformationRetraction

/-! A compact band obtained by truncating two disjoint ends
is a strong deformation retract of the manifold. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (d + 1) → ℝ) M]
variable {E H P E' H' Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace Q] [ChartedSpace H' Q]
variable {I₀ : ModelWithCorners ℝ E H} {I₁ : ModelWithCorners ℝ E' H'}

set_option maxHeartbeats 5200000 in
/-- Truncating two disjoint cylindrical ends yields a strong
deformation retraction onto the region between their slices. -/
theorem exists_cylindrical_core_deformation_retraction
    (C : ProperCylindricalEnd (d := d) I₀ P M) (D : ProperCylindricalEnd (d := d) I₁ Q M)
    (hDisj : Disjoint (C.region : Set M) D.region) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let K := (C.openTail a ∪ D.openTail b)ᶜ
    ∃ r : C(M, K), (ContinuousMap.id M).HomotopicRel ((ContinuousMap.subtypeVal K).comp r) K := by
  let K := (C.openTail a ∪ D.openTail b)ᶜ
  obtain ⟨r, F, hR, hF, _⟩ := C.exists_truncation_homotopy a ha
  obtain ⟨s, G, hS, hG, hStay⟩ := D.exists_truncation_homotopy b hb
  have hCore (x : M) : s (r x) ∈ K := by
    rintro (hc | hd)
    · by_cases h : r x ∈ D.region
      · have he : G (1, r x) ∈ D.region := hStay 1 (r x) h
        rw [G.apply_one] at he
        exact Set.disjoint_left.mp hDisj (C.openTail_subset_region a hc) he
      · have he := hG 1 (r x) (fun hTail => h (D.openTail_subset_region b hTail))
        rw [G.apply_one] at he
        exact hR x (he ▸ hc)
    · exact hS (r x) hd
  let R : C(M, K) := ⟨fun x => ⟨s (r x), hCore x⟩,
    (s.continuous.comp r.continuous).subtype_mk _⟩
  let L : C(I × M, M) :=
    ⟨fun z => G (z.1, F z), G.continuous.comp (continuous_fst.prodMk F.continuous)⟩
  refine ⟨R, ⟨{ toHomotopy := ⟨L, ?_, ?_⟩, prop' := ?_ }⟩⟩
  · intro x
    change G (0, F (0, x)) = x
    rw [F.apply_zero, G.apply_zero]
    rfl
  · intro x
    change G (1, F (1, x)) = s (r x)
    rw [F.apply_one, G.apply_one]
  · intro t x hx
    change G (t, F (t, x)) = x
    rw [hF t x (fun hc => hx (Or.inl hc)), hG t x (fun hd => hx (Or.inr hd))]

/-- The core inclusion is a homotopy equivalence, with a
retraction preserving every point of the core. -/
theorem exists_cylindrical_core_homotopyEquiv
    (C : ProperCylindricalEnd (d := d) I₀ P M) (D : ProperCylindricalEnd (d := d) I₁ Q M)
    (hDisj : Disjoint (C.region : Set M) D.region) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let K := (C.openTail a ∪ D.openTail b)ᶜ
    ∃ E : ContinuousMap.HomotopyEquiv M K, E.invFun = ContinuousMap.subtypeVal K ∧
      ∀ y : K, E y.val = y := by
  let K := (C.openTail a ∪ D.openTail b)ᶜ
  obtain ⟨r, H⟩ := exists_cylindrical_core_deformation_retraction C D hDisj ha hb
  let j := ContinuousMap.subtypeVal K
  have hFix (x : K) : r x.val = x := Subtype.ext (H.fst_eq_snd x.property).symm
  have hrj : r.comp j = ContinuousMap.id K := ContinuousMap.ext hFix
  exact ⟨⟨r, j, H.symm.homotopic, hrj ▸ ContinuousMap.Homotopic.refl _⟩, rfl, hFix⟩

end

end Uniruledness.AbelianCover

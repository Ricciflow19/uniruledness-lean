import Uniruledness.AbelianCover.SupportedLinearHeightGerm

/-! Extend a supported change of regular height coordinates
by the identity on the rest of the manifold. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {V D M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M]

set_option maxHeartbeats 9000000 in
/-- Conjugation on a regular height chart transports a supported
coordinate change to the whole manifold. Its support is still
compact and its action in the original chart is exact. -/
theorem exists_height_preserving_ambient_extension_of_supported_chart_map
    (f : M → ℝ) (C : OpenPartialHomeomorph (ℝ × V) M)
    (hC : ContMDiffOn (J (ℝ × V)) (J D) ∞ C C.source)
    (hCi : ContMDiffOn (J D) (J (ℝ × V)) ∞ C.symm C.target)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.1)
    (T : OpenPartialHomeomorph (ℝ × V) (ℝ × V)) (hTs : T.source = univ) (hTt : T.target = univ)
    (hT : ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ T)
    (hTi : ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ T.symm)
    (hHeightT : ∀ z, (T z).1 = z.1) {K : Set (ℝ × V)}
    (hK : IsCompact K) (hKC : K ⊆ C.source) (hOff : EqOn T id Kᶜ) :
    ∃ Ψ : OpenPartialHomeomorph M M, Ψ.source = univ ∧ Ψ.target = univ ∧
      ContMDiff (J D) (J D) ∞ Ψ ∧ ContMDiff (J D) (J D) ∞ Ψ.symm ∧
      (∀ x, f (Ψ x) = f x) ∧ EqOn Ψ id (C '' K)ᶜ ∧
      (∀ z ∈ C.source, T z ∈ C.source ∧ Ψ (C z) = C (T z)) ∧
      ∀ z ∈ C.source, T.symm z ∈ C.source ∧ Ψ.symm (C z) = C (T.symm z) := by
  classical
  have hLeft (z : ℝ × V) : T.symm (T z) = z := T.left_inv (hTs.symm ▸ mem_univ z)
  have hRight (z : ℝ × V) : T (T.symm z) = z := T.right_inv (hTt.symm ▸ mem_univ z)
  have hOffI : EqOn T.symm id Kᶜ := by
    intro z hz
    have he := hLeft z
    rwa [hOff hz] at he
  have hMapT : MapsTo T C.source C.source := by
    intro z hz
    by_contra ht
    have htK : T z ∈ Kᶜ := fun he => ht (hKC he)
    have he := hOffI htK
    rw [hLeft] at he
    change z = T z at he
    exact ht (he ▸ hz)
  have hMapTi : MapsTo T.symm C.source C.source := by
    intro z hz
    by_contra ht
    have htK : T.symm z ∈ Kᶜ := fun he => ht (hKC he)
    have he := hOff htK
    rw [hRight] at he
    change z = T.symm z at he
    exact ht (he ▸ hz)
  let F (x : M) := if x ∈ C.target then C (T (C.symm x)) else x
  let G (x : M) := if x ∈ C.target then C (T.symm (C.symm x)) else x
  have hFC (z : ℝ × V) (hz : z ∈ C.source) : F (C z) = C (T z) := by
    simp only [F, ite_eq_left (C.map_source hz), C.left_inv hz]
  have hGC (z : ℝ × V) (hz : z ∈ C.source) : G (C z) = C (T.symm z) := by
    simp only [G, ite_eq_left (C.map_source hz), C.left_inv hz]
  have hFG (x : M) : F (G x) = x := by
    by_cases hx : x ∈ C.target
    · let z := C.symm x
      have hz := C.map_target hx
      rw [← C.right_inv hx, hGC z hz, hFC _ (hMapTi hz), hRight]
    · simp only [F, G, ite_eq_right hx]
  have hGF (x : M) : G (F x) = x := by
    by_cases hx : x ∈ C.target
    · let z := C.symm x
      have hz := C.map_target hx
      rw [← C.right_inv hx, hFC z hz, hGC _ (hMapT hz), hLeft]
    · simp only [F, G, ite_eq_right hx]
  have hKImage : IsCompact (C '' K) := hK.image_of_continuousOn (C.continuousOn.mono hKC)
  have hOffF : EqOn F id (C '' K)ᶜ := by
    intro x hx
    by_cases hxt : x ∈ C.target
    · have hz : C.symm x ∈ Kᶜ := fun h => hx ⟨C.symm x, h, C.right_inv hxt⟩
      simp only [F, ite_eq_left hxt, hOff hz, id_eq, C.right_inv hxt]
    · exact ite_eq_right hxt
  have hOffG : EqOn G id (C '' K)ᶜ := by
    intro x hx
    have he := hGF x
    rwa [hOffF hx] at he
  have hSm (H : M → M) (B : (ℝ × V) → ℝ × V)
      (hB : ContMDiff (J (ℝ × V)) (J (ℝ × V)) ∞ B)
      (hBC : MapsTo B C.source C.source)
      (hHC : ∀ z ∈ C.source, H (C z) = C (B z))
      (hHOff : EqOn H id (C '' K)ᶜ) : ContMDiff (J D) (J D) ∞ H := by
    intro x
    by_cases hx : x ∈ C.target
    · have hZ := C.map_target hx
      have hCore := (hC.contMDiffAt (C.open_source.mem_nhds (hBC hZ))).comp x
        (hB.contMDiffAt.comp x (hCi.contMDiffAt (C.open_target.mem_nhds hx)))
      apply hCore.congr_of_eventuallyEq
      filter_upwards [C.open_target.eventually_mem hx] with y hy
      change H y = C (B (C.symm y))
      exact (congrArg H (C.right_inv hy)).symm.trans (hHC _ (C.map_target hy))
    · have hx' : x ∈ (C '' K)ᶜ := fun h => hx (by
        obtain ⟨z, hz, rfl⟩ := h
        exact C.map_source (hKC hz))
      exact contMDiffAt_id.congr_of_eventuallyEq ((hKImage.isClosed.isOpen_compl.eventually_mem hx').mono hHOff)
  have hF := hSm F T hT hMapT hFC hOffF
  have hG := hSm G T.symm hTi hMapTi hGC hOffG
  let e : M ≃ₜ M :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      continuous_toFun := hF.continuous, continuous_invFun := hG.continuous }
  let Ψ := e.toOpenPartialHomeomorph
  refine ⟨Ψ, rfl, rfl, hF, hG, ?_, hOffF, fun z hz => ⟨hMapT hz, hFC z hz⟩,
    fun z hz => ⟨hMapTi hz, hGC z hz⟩⟩
  intro x
  change f (F x) = f x
  by_cases hx : x ∈ C.target
  · let z := C.symm x
    have hz := C.map_target hx
    rw [← C.right_inv hx, hFC z hz, hHeight _ (hMapT hz), hHeight _ hz, hHeightT]
  · simp only [F, ite_eq_right hx]

end

end Uniruledness.AbelianCover

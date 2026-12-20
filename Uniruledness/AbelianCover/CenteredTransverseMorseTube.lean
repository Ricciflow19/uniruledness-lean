import Uniruledness.AbelianCover.MorseEndpointParameterCoordinates

/-! Put a regular transverse connecting tube into centered height
coordinates with the negative transverse factor first. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {E V E' D M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

/-- Recenter a product regular tube, exchange the order of its factors,
and restrict it to a regular height window. -/
theorem exists_centered_transverse_morse_tube
    (f : M → ℝ) (Back Forward : M → Prop)
    (T : OpenPartialHomeomorph ((V × E') × ℝ) M)
    (hT : ContMDiffOn ((J (V × E')).prod (J ℝ)) (J D) ∞ T T.source)
    (hTi : ContMDiffOn (J D) ((J (V × E')).prod (J ℝ)) ∞ T.symm T.target)
    (v₀ : V) (e₀ : E') {m a b : ℝ} (hm : m ∈ Ioo a b)
    (hSrc : ((v₀, e₀), m) ∈ T.source)
    (hLevel : ∀ z ∈ T.source, f (T z) = z.2 ∧
      (Back (T z) ↔ z.1.2 = e₀) ∧ (Forward (T z) ↔ z.1.1 = v₀))
    (L : E ≃L[ℝ] E') :
    ∃ C : OpenPartialHomeomorph (ℝ × (E × V)) M,
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ C C.source ∧
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ C.symm C.target ∧
      (m, (0 : E × V)) ∈ C.source ∧ C (m, 0) = T ((v₀, e₀), m) ∧
      C.target ⊆ f ⁻¹' Ioo a b ∧
      (∀ z ∈ C.source, f (C z) = z.1 ∧
        (Back (C z) ↔ z.2.1 = 0) ∧ (Forward (C z) ↔ z.2.2 = 0)) := by
  let F (z : ℝ × (E × V)) : (V × E') × ℝ :=
    ((z.2.2 + v₀, L z.2.1 + e₀), z.1)
  let G (z : (V × E') × ℝ) : ℝ × (E × V) :=
    (z.2, L.symm (z.1.2 - e₀), z.1.1 - v₀)
  have hF : ContDiff ℝ ∞ F := by
    exact (((contDiff_snd.comp contDiff_snd).add contDiff_const).prodMk
      ((L.contDiff.comp (contDiff_fst.comp contDiff_snd)).add contDiff_const)).prodMk contDiff_fst
  have hG : ContDiff ℝ ∞ G := by
    exact (contDiff_snd.prodMk
      ((L.symm.contDiff.comp ((contDiff_snd.comp contDiff_fst).sub contDiff_const)).prodMk
        ((contDiff_fst.comp contDiff_fst).sub contDiff_const)))
  let A : (ℝ × (E × V)) ≃ₜ ((V × E') × ℝ) :=
    { toFun := F, invFun := G, left_inv := by intro z; simp [F,G],
      right_inv := by intro z; simp [F,G],
      continuous_toFun := hF.continuous, continuous_invFun := hG.continuous }
  let I := A.toOpenPartialHomeomorph
  have hToProd : ContMDiff (J ((V × E') × ℝ)) ((J (V × E')).prod (J ℝ)) ∞
      (id : (V × E') × ℝ → (V × E') × ℝ) :=
    contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  have hFromProd : ContMDiff ((J (V × E')).prod (J ℝ)) (J ((V × E') × ℝ)) ∞
      (id : (V × E') × ℝ → (V × E') × ℝ) := by
    let A₀ := ContinuousLinearMap.inl ℝ (V × E') ℝ
    let A₁ := ContinuousLinearMap.inr ℝ (V × E') ℝ
    have hA₀ : ContMDiff ((J (V × E')).prod (J ℝ)) (J ((V × E') × ℝ)) ∞
        (fun z : (V × E') × ℝ => A₀ z.1) := A₀.contDiff.contMDiff.comp contMDiff_fst
    have hA₁ : ContMDiff ((J (V × E')).prod (J ℝ)) (J ((V × E') × ℝ)) ∞
        (fun z : (V × E') × ℝ => A₁ z.2) := A₁.contDiff.contMDiff.comp contMDiff_snd
    have he : (fun z : (V × E') × ℝ => A₀ z.1 + A₁ z.2) = id := by
      funext z
      change (z.1 + 0, 0 + z.2) = z
      simp
    exact he ▸ hA₀.add hA₁
  have hI : ContMDiff (J (ℝ × (E × V))) ((J (V × E')).prod (J ℝ)) ∞ I :=
    hToProd.comp hF.contMDiff
  have hIi : ContMDiff ((J (V × E')).prod (J ℝ)) (J (ℝ × (E × V))) ∞ I.symm :=
    hG.contMDiff.comp hFromProd
  let C₀ := I.trans T
  let O := (Prod.fst : ℝ × (E × V) → ℝ) ⁻¹' Ioo a b
  let C := C₀.restrOpen O (isOpen_Ioo.preimage continuous_fst)
  have hC₀ : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ C₀ C₀.source :=
    hT.comp hI.contMDiffOn inter_subset_right
  have hC₀i : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ C₀.symm C₀.target :=
    hIi.comp_contMDiffOn (hTi.mono inter_subset_left)
  have hEq (z : ℝ × (E × V)) : C z = T (F z) := rfl
  refine ⟨C, hC₀.mono inter_subset_left, hC₀i.mono inter_subset_left, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨mem_univ _, ?_⟩, hm⟩
    change F (m, 0) ∈ T.source
    simpa [F] using hSrc
  · rw [hEq]; simp [F]
  · intro y hy
    let z := C.symm y
    have hz := C.map_target hy
    have he : y = C z := (C.right_inv hy).symm
    have hFz : F z ∈ T.source := hz.1.2
    have hH := (hLevel _ hFz).1
    change f (T (F z)) = z.1 at hH
    change f y ∈ Ioo a b
    rw [he, hEq, hH]
    exact hz.2
  · intro z hz
    obtain ⟨hH, hB, hFor⟩ := hLevel (F z) hz.1.2
    rw [hEq]
    refine ⟨hH, ?_, ?_⟩
    · rw [hB]
      change L z.2.1 + e₀ = e₀ ↔ z.2.1 = 0
      rw [add_eq_right, map_eq_zero_iff L L.injective]
    · rw [hFor]
      change z.2.2 + v₀ = v₀ ↔ z.2.2 = 0
      exact add_eq_right

end

end Uniruledness.AbelianCover

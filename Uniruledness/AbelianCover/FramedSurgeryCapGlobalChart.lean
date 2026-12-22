import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph
import Uniruledness.AbelianCover.HalfSpaceInteriorCoordinates
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! A surgery cap has a single chart. The first coordinate of its
disk is used as the logarithmic radius of the sphere factor. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

private abbrev capOpen (b : ℝ) : Opens (E × Sphere V) :=
  ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩

private abbrev I := (J E).prod (𝓡 n)

private def capSplitCoordinates (L : E ≃L[ℝ] Euc m × ℝ) :
    (E × Sphere V) ≃ₜ (Euc m × (ℝ × Sphere V)) :=
  (L.toHomeomorph.prodCongr (Homeomorph.refl (Sphere V))).trans (Homeomorph.prodAssoc _ _ _)

private def capPolarCoordinates (L : E ≃L[ℝ] Euc m × ℝ) (q : Sphere V) :
    OpenPartialHomeomorph (E × Sphere V) (Euc m × V) :=
  (capSplitCoordinates L).toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl (Euc m)).prod (logarithmicPolarHomeomorph q))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Fact (finrank ℝ E = m + 1)] in
private theorem capPolarCoordinates_source (L : E ≃L[ℝ] Euc m × ℝ) (q : Sphere V) :
    (capPolarCoordinates L q).source = univ := by
  simp [capPolarCoordinates]

set_option maxHeartbeats 4200000 in
private def capPolarPartialDiffeomorph (L : E ≃L[ℝ] Euc m × ℝ) (q : Sphere V) :
    PartialDiffeomorph (I (E := E) (n := n)) (J (Euc m × V)) (E × Sphere V) (Euc m × V) ∞ := by
  let T := capPolarCoordinates L q
  let P := logarithmicPolarHomeomorph q
  refine { toPartialEquiv := T.toPartialEquiv
           open_source := T.open_source
           open_target := T.open_target
           contMDiffOn_toFun := ?_
           contMDiffOn_invFun := ?_ }
  · have h₁ : ContMDiff (J E) (J (Euc m)) ∞ (fun x => (L x).1) := L.contDiff.fst.contMDiff
    have h₂ : ContMDiff (J E) (J ℝ) ∞ (fun x => (L x).2) := L.contDiff.snd.contMDiff
    have h : ContMDiff (I (E := E) (n := n)) (J (Euc m × V)) ∞
        (fun x : E × Sphere V => ((L x.1).1, P ((L x.1).2, x.2))) :=
      (h₁.comp contMDiff_fst).prodMk_space
        ((logarithmicPolarHomeomorph_contMDiff q).comp ((h₂.comp contMDiff_fst).prodMk contMDiff_snd))
    exact h.contMDiffOn
  · have hT : T.target = univ ×ˢ P.target := by
      simp [T, P, capPolarCoordinates]
    have hFst : ContMDiff (J (Euc m × V)) (J (Euc m)) ∞ (Prod.fst : Euc m × V → Euc m) :=
      contDiff_fst.contMDiff
    have hSnd : ContMDiff (J (Euc m × V)) (J V) ∞ (Prod.snd : Euc m × V → V) :=
      contDiff_snd.contMDiff
    have hP : ContMDiffOn (J (Euc m × V)) ((J ℝ).prod (𝓡 n)) ∞
        (fun x : Euc m × V => P.symm x.2) T.target :=
      (logarithmicPolarHomeomorph_symm_contMDiffOn q).comp hSnd.contMDiffOn
        (fun x hx => (show x ∈ univ ×ˢ P.target from hT ▸ hx).2)
    have hRad : ContMDiffOn (J (Euc m × V)) (J ℝ) ∞
        (fun x : Euc m × V => (P.symm x.2).1) T.target :=
      contMDiff_fst.comp_contMDiffOn hP
    have hSph : ContMDiffOn (J (Euc m × V)) (𝓡 n) ∞
        (fun x : Euc m × V => (P.symm x.2).2) T.target :=
      contMDiff_snd.comp_contMDiffOn hP
    have h₁ : ContMDiff (J (Euc m)) (J E) ∞ (fun x => L.symm (x, 0)) :=
      (L.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have h₂ : ContMDiff (J ℝ) (J E) ∞ (fun x => L.symm (0, x)) :=
      (L.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    have hE : ContMDiffOn (J (Euc m × V)) (J E) ∞
        (fun x : Euc m × V => L.symm (x.1, (P.symm x.2).1)) T.target := by
      apply ((h₁.comp hFst).contMDiffOn.add (h₂.comp_contMDiffOn hRad)).congr
      intro x _
      change L.symm (x.1, (P.symm x.2).1) = L.symm (x.1, 0) + L.symm (0, (P.symm x.2).1)
      rw [← map_add]
      simp
    exact hE.prodMk hSph

set_option maxHeartbeats 6400000 in
/-- The native disk times sphere cap has global half-space coordinates
whose target lies in the interior of the model. -/
theorem exists_halfSpace_surgeryCap_global_chart (q : Sphere V) {b : ℝ} (hb : 0 < b) :
    let K := capOpen (E := E) (V := V) b
    ∃ T : PartialDiffeomorph (I (E := E) (n := n)) (𝓡∂ (m + n + 1))
        K (EuclideanHalfSpace (m + n + 1)) ∞,
      T.source = univ ∧ T.target ⊆ {v | 0 < v.val 0} := by
  intro K
  let L : E ≃L[ℝ] Euc m × ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self]
    exact Fact.out)
  let G : (Euc m × V) ≃L[ℝ] Euc (m + n + 1) := ContinuousLinearEquiv.ofFinrankEq (by
    change finrank ℝ (Euc m × V) = finrank ℝ (Euc (m + n + 1))
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Fact.out (p := finrank ℝ V = n + 1)]
    omega)
  let D : (Euc m × V) ≃ₘ^∞⟮J (Euc m × V), J (Euc (m + n + 1))⟯ Euc (m + n + 1) :=
    { toEquiv := G.toEquiv, contMDiff_toFun := G.contDiff.contMDiff,
      contMDiff_invFun := G.symm.contDiff.contMDiff }
  let A := opensInclusion_partialDiffeomorph (I := I (E := E) (n := n)) K
    ⟨⟨(0, q), by simpa [K, capOpen] using hb⟩⟩
  let B := capPolarPartialDiffeomorph (n := n) L q
  let C := expFirstPartialDiffeomorph (m + n + 1)
  let T := ((A.trans B).trans D.toPartialDiffeomorph).trans C
  have hD : D.toPartialDiffeomorph.source = univ := rfl
  refine ⟨T, ?_, ?_⟩
  · ext x
    simp [T, A, B, C, PartialDiffeomorph.trans, capPolarPartialDiffeomorph,
      capPolarCoordinates_source, opensInclusion_partialDiffeomorph, expFirstPartialDiffeomorph,
      expFirstOpenPartialHomeomorph, hD]
  · intro v hv
    have h : v ∈ C.target := hv.1
    exact h

end

end Uniruledness.AbelianCover

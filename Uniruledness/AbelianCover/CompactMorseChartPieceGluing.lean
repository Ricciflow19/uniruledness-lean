import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-! Smooth chart pieces with a common germ on their compact overlap
can be joined around the union of the two compact sets. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {D E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

set_option maxHeartbeats 7800000 in
/-- Two smooth charts glue near the union of compact source pieces
when they have the same germs at common points and no accidental
coincidences of their compact images. -/
theorem exists_smooth_chart_gluing_two_compact_pieces
    (P Q : OpenPartialHomeomorph D M) {A B : Set D}
    (hA : IsCompact A) (hB : IsCompact B) (hAP : A ⊆ P.source) (hBQ : B ⊆ Q.source)
    (hP : ContMDiffOn (J D) (J E) ∞ P P.source)
    (hPi : ContMDiffOn (J E) (J D) ∞ P.symm P.target)
    (hQ : ContMDiffOn (J D) (J E) ∞ Q Q.source)
    (hQi : ContMDiffOn (J E) (J D) ∞ Q.symm Q.target)
    (hAgree : ∀ x ∈ A ∩ B, (P : D → M) =ᶠ[𝓝 x] Q)
    (hCoincidence : ∀ x ∈ A, ∀ y ∈ B, P x = Q y → x = y) :
    ∃ S : OpenPartialHomeomorph D M, A ∪ B ⊆ S.source ∧
      ContMDiffOn (J D) (J E) ∞ S S.source ∧
      ContMDiffOn (J E) (J D) ∞ S.symm S.target ∧
      (∀ x ∈ A, (S : D → M) =ᶠ[𝓝 x] P) ∧ (∀ x ∈ B, (S : D → M) =ᶠ[𝓝 x] Q) ∧
      ∀ x ∈ S.source, (x ∈ P.source ∧ S x = P x) ∨ (x ∈ Q.source ∧ S x = Q x) := by
  classical
  let O := interior {x : D | P x = Q x}
  have hO : IsOpen O := isOpen_interior
  have hAB : A ∩ B ⊆ O := fun x hx => mem_interior_iff_mem_nhds.mpr (hAgree x hx)
  have hDisj : Disjoint (A \ O) (B \ O) :=
    disjoint_left.mpr (fun _ hx hy => hx.2 (hAB ⟨hx.1, hy.1⟩))
  obtain ⟨U₀, V₀, hU₀, hV₀, hAU, hBV, hUV⟩ :=
    normal_separation (hA.isClosed.inter hO.isClosed_compl) (hB.isClosed.inter hO.isClosed_compl) hDisj
  let U := (U₀ ∪ O) ∩ P.source
  let V := (V₀ ∪ O) ∩ Q.source
  have hU : IsOpen U := (hU₀.union hO).inter P.open_source
  have hV : IsOpen V := (hV₀.union hO).inter Q.open_source
  have hA' : A ⊆ U := fun x hx => ⟨by
    by_cases ho : x ∈ O
    · exact Or.inr ho
    · exact Or.inl (hAU ⟨hx, ho⟩), hAP hx⟩
  have hB' : B ⊆ V := fun x hx => ⟨by
    by_cases ho : x ∈ O
    · exact Or.inr ho
    · exact Or.inl (hBV ⟨hx, ho⟩), hBQ hx⟩
  have hSame (x : D) (hx : x ∈ U) (hy : x ∈ V) : P x = Q x := by
    have ho : x ∈ O := by
      rcases hx.1 with hu | ho
      · exact hy.1.resolve_left (fun hv => disjoint_left.mp hUV hu hv)
      · exact ho
    exact interior_subset ho
  let g (x : D) := if x ∈ U then P x else Q x
  have hgP : EqOn g P U := fun _ hz => ite_eq_left hz
  have hgQ : EqOn g Q V := fun x hz => by
    by_cases hu : x ∈ U
    · exact (ite_eq_left hu).trans (hSame x hu hz)
    · exact ite_eq_right hu
  have hLoc : IsLocalDiffeomorphOn (J D) (J E) ∞ g (A ∪ B) := by
    rintro ⟨x, hx | hx⟩
    · let P' := P.restrOpen U hU
      let e : PartialDiffeomorph (J D) (J E) D M ∞ := {
        toPartialEquiv := P'.toPartialEquiv
        open_source := P'.open_source
        open_target := P'.open_target
        contMDiffOn_toFun := hP.mono inter_subset_left
        contMDiffOn_invFun := hPi.mono inter_subset_left }
      exact ⟨e, ⟨hAP hx, hA' hx⟩, fun _ hz => hgP hz.2⟩
    · let Q' := Q.restrOpen V hV
      let e : PartialDiffeomorph (J D) (J E) D M ∞ := {
        toPartialEquiv := Q'.toPartialEquiv
        open_source := Q'.open_source
        open_target := Q'.open_target
        contMDiffOn_toFun := hQ.mono inter_subset_left
        contMDiffOn_invFun := hQi.mono inter_subset_left }
      exact ⟨e, ⟨hBQ hx, hB' hx⟩, fun _ hz => hgQ hz.2⟩
  have hInj : InjOn g (A ∪ B) := by
    rintro x (hx | hx) y (hy | hy) he
    · exact P.injOn (hAP hx) (hAP hy) ((hgP (hA' hx)).symm.trans (he.trans (hgP (hA' hy))))
    · exact hCoincidence x hx y hy ((hgP (hA' hx)).symm.trans (he.trans (hgQ (hB' hy))))
    · exact (hCoincidence y hy x hx ((hgP (hA' hy)).symm.trans (he.symm.trans (hgQ (hB' hx))))).symm
    · exact Q.injOn (hBQ hx) (hBQ hy) ((hgQ (hB' hx)).symm.trans (he.trans (hgQ (hB' hy))))
  obtain ⟨S, hS, hSR, _, hSg, hSm, hSi⟩ :=
    exists_openPartialHomeomorph_near_compact (J D) (J E) g (hA.union hB) (hU.union hV)
      (union_subset_union hA' hB') hInj hLoc
  refine ⟨S, hS, hSm, hSi, ?_, ?_, ?_⟩
  · intro x hx
    filter_upwards [hU.eventually_mem (hA' hx)] with z hz
    exact (congrFun hSg z).trans (hgP hz)
  · intro x hx
    filter_upwards [hV.eventually_mem (hB' hx)] with z hz
    exact (congrFun hSg z).trans (hgQ hz)
  · intro x hx
    rcases hSR hx with hu | hv
    · exact Or.inl ⟨hu.2, (congrFun hSg x).trans (hgP hu)⟩
    · exact Or.inr ⟨hv.2, (congrFun hSg x).trans (hgQ hv)⟩

end

end Uniruledness.AbelianCover

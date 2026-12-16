import Uniruledness.AbelianCover.MorseCriticalCellAttachment
import Uniruledness.AbelianCover.DiskAttachmentBoundaryQuotient
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! The fundamental group across a Morse critical point of
index at least two is the quotient by its attaching map. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1800 in
/-- An isolated critical point of index at least two presents
the upper sublevel fundamental group as the lower sublevel
group with the embedded Morse attaching sphere killed. -/
theorem exists_morse_critical_crossing_fundamentalGroup_inclusion
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f) {p : M} (hp : mfderiv (J I) R f p = 0)
    (hMorse : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    (hIndex : 2 ≤ morseCriticalIndex (I := I) f p)
    {ε : ℝ} (hε : 0 < ε) (hCompact : IsCompact (f ⁻¹' Icc (f p - ε) (f p + ε)))
    (hCrit : ∀ x, f x ∈ Icc (f p - ε) (f p + ε) → mfderiv (J I) R f x = 0 → x = p)
    (hPath : ∀ a ∈ Ioo (0 : ℝ) ε, IsPathConnected (f ⁻¹' Iic (f p - a))) :
    let H := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
    ∃ hH : H.IsSymm,
      let E := EuclideanSpace ℝ {i // morseNegativeEigenvalue H hH i}
      ∃ a ∈ Ioo (0 : ℝ) ε, ∃ b ∈ Ioo (0 : ℝ) ε,
        ∃ e : C(closedBall (0 : E) (Real.sqrt a), M),
          IsClosedEmbedding e ∧
          let L := f ⁻¹' Iic (f p - a)
          let U := f ⁻¹' Iic (f p + b)
          ∃ hAttach : ∀ v : closedBall (0 : E) (Real.sqrt a), e v ∈ L ↔ v.val ∈ sphere 0 (Real.sqrt a),
            ∃ (s : sphere (0 : E) (Real.sqrt a)) (i : C(L, U)),
              let A := diskAttachmentBoundaryMap L e hAttach
              let N := Subgroup.normalClosure (range (FundamentalGroup.map A s))
              (∀ z : L, (i z).val = z.val) ∧
              Surjective (FundamentalGroup.map i (A s)) ∧ (FundamentalGroup.map i (A s)).ker = N := by
  obtain ⟨hH, c, hcp, hc₀, hc, hci, hQ⟩ := exists_manifoldSmoothMorseNormalForm_with_signature f p hf hp hMorse
  obtain ⟨a, ha, b, hb, hTarget, hKU, s, hS⟩ :=
    exists_morse_singleCritical_sublevel_deformation_retraction hf c hc hci hcp hc₀ hQ hε hCompact hCrit
  obtain ⟨e, hE, hRange, _, hSphere⟩ := exists_morseChartNegativeDisk_attachment f c (f p) hQ ha.1.le hTarget
  let H := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
  let E := EuclideanSpace ℝ {i // morseNegativeEigenvalue H hH i}
  let L := f ⁻¹' Iic (f p - a)
  let U := f ⁻¹' Iic (f p + b)
  let W := diskAttachmentCarrier L e
  have hClosed : IsClosed L := isClosed_Iic.preimage hf.continuous
  have hAttach (v : closedBall (0 : E) (Real.sqrt a)) : e v ∈ L ↔ v.val ∈ sphere 0 (Real.sqrt a) :=
    hSphere v
  have hRank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank ℝ E]
    exact_mod_cast ((Nat.lt_of_succ_le hIndex).trans_eq (morseCriticalIndex_eq_finrank f p hH))
  have hR : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha.1
  have hSph := isPathConnected_sphere hRank (0 : E) hR.le
  obtain ⟨q, hq⟩ := hSph.nonempty
  let z : sphere (0 : E) (Real.sqrt a) := ⟨q, hq⟩
  let A := diskAttachmentBoundaryMap L e hAttach
  let k : C(L, W) := ⟨fun v => ⟨v.val, Or.inl v.property⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨hSurj, hKer⟩ := diskAttachment_fundamentalGroup_inclusion_of_boundary hR L hClosed (hPath a ha) e hE
    hAttach hSph z
  let Claim (T : Set M) : Prop :=
    ∃ hT : T ⊆ U,
      let j : C(T, U) := ⟨fun x => ⟨x.val, hT x.property⟩, continuous_subtype_val.subtype_mk _⟩
      ∃ r : C(U, T), (ContinuousMap.id U).HomotopicRel (j.comp r) (Subtype.val ⁻¹' T)
  have hClaim : Claim (L ∪ morseChartNegativeDisk c a) := ⟨hKU, s, hS⟩
  have hW : W = L ∪ morseChartNegativeDisk c a := congrArg (fun T => L ∪ T) hRange
  obtain ⟨hIncl, r, ⟨hHom⟩⟩ := hW.symm ▸ hClaim
  let j : C(W, U) := ⟨fun u => ⟨u.val, hIncl u.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hBack : r.comp j = ContinuousMap.id W := by
    apply ContinuousMap.ext
    intro u
    have h := hHom.fst_eq_snd (show j u ∈ Subtype.val ⁻¹' W from u.property)
    apply Subtype.ext
    exact congrArg (fun z : U => z.val) h.symm
  let R : ContinuousMap.HomotopyEquiv W U :=
    ⟨j, r, hBack.symm ▸ ContinuousMap.Homotopic.refl _, ⟨hHom.toHomotopy.symm⟩⟩
  let i := j.comp k
  have hJ := fundamentalGroup_map_bijective_of_homotopyEquiv R (k (A z))
  refine ⟨hH, a, ha, b, hb, e, hE, hAttach, z, i, fun _ => rfl, ?_, ?_⟩
  · change Surjective (FundamentalGroup.map (j.comp k) (A z))
    rw [fundamentalGroup_map_comp']
    exact hJ.2.comp hSurj
  · change (FundamentalGroup.map (j.comp k) (A z)).ker = _
    rw [fundamentalGroup_map_comp', MonoidHom.ker_comp_of_injective _ _ hJ.1]
    exact hKer

/-- The inclusion across an isolated Morse critical point
of index at least two gives the attaching-sphere quotient. -/
theorem exists_morse_critical_crossing_fundamentalGroup_quotient
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f) {p : M} (hp : mfderiv (J I) R f p = 0)
    (hMorse : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    (hIndex : 2 ≤ morseCriticalIndex (I := I) f p)
    {ε : ℝ} (hε : 0 < ε) (hCompact : IsCompact (f ⁻¹' Icc (f p - ε) (f p + ε)))
    (hCrit : ∀ x, f x ∈ Icc (f p - ε) (f p + ε) → mfderiv (J I) R f x = 0 → x = p)
    (hPath : ∀ a ∈ Ioo (0 : ℝ) ε, IsPathConnected (f ⁻¹' Iic (f p - a))) :
    let H := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
    ∃ hH : H.IsSymm,
      let E := EuclideanSpace ℝ {i // morseNegativeEigenvalue H hH i}
      ∃ a ∈ Ioo (0 : ℝ) ε, ∃ b ∈ Ioo (0 : ℝ) ε,
        ∃ e : C(closedBall (0 : E) (Real.sqrt a), M),
          IsClosedEmbedding e ∧
          let L := f ⁻¹' Iic (f p - a)
          let U := f ⁻¹' Iic (f p + b)
          ∃ hAttach : ∀ v : closedBall (0 : E) (Real.sqrt a), e v ∈ L ↔ v.val ∈ sphere 0 (Real.sqrt a),
            ∃ (s : sphere (0 : E) (Real.sqrt a)) (x : U),
              let A := diskAttachmentBoundaryMap L e hAttach
              let N := Subgroup.normalClosure (range (FundamentalGroup.map A s))
              Nonempty ((FundamentalGroup L (A s) ⧸ N) ≃* FundamentalGroup U x) := by
  obtain ⟨hH, a, ha, b, hb, e, hE, hAttach, s, i, _, hS, hK⟩ :=
    exists_morse_critical_crossing_fundamentalGroup_inclusion f hf hp hMorse hIndex hε hCompact hCrit hPath
  exact ⟨hH, a, ha, b, hb, e, hE, hAttach, s, i (diskAttachmentBoundaryMap _ e hAttach s),
    ⟨QuotientGroup.liftEquiv _ hS hK.symm⟩⟩

end

end Uniruledness.AbelianCover

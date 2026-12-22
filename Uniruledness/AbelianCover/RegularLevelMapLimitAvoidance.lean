import Uniruledness.AbelianCover.CompactSliceCountableAvoidance
import Uniruledness.AbelianCover.MorseLevelIsotopyRealization
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

/-! An isotopy of the reference level can remove every backward limit
of a smooth map from a prescribed countable family of Morse sheets. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {I M D P : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold (J D) ∞ P] [SecondCountableTopology P]

set_option maxHeartbeats 9500000 in
/-- Vary the regular level's ambient isotopy and realize its inverse
by a gradient-field modification in the lower strip. Avoidance is
simultaneous for the whole reference map, while forward limits and
height slopes are preserved. -/
theorem exists_gradientFlow_avoiding_backward_sheets_on_reference_map
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    {l a₀ a₁ a₂ b u : ℝ} (hl : l < a₀) (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂)
    (ha₂ : a₂ < b) (hb : b < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    {d : ℕ} (L : RegularLevelAtlas (I := I) f b d)
    [Nonempty {x : M // f x = b}]
    (Q : Set M) [Countable Q]
    (hSheets : ∀ q : Q, ∀ G : Opens M,
      ∃ n : ℕ, finrank ℝ D + n < d + 1 ∧
        ∃ (B : ℕ → Opens (Euc n)) (j : ∀ k, B k → G),
          (∀ k, ContMDiff (J (Euc n)) (J (I → ℝ)) ∞ (j k)) ∧
          {x : G | Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 q.val)} = ⋃ k, range (j k)) :
    let N := {x : M // f x = b}
    letI := L.chartedSpace
    ∀ e : P → N, ContMDiff (J D) (J (Fin d → ℝ)) ∞ e →
      ∃ G : CompactGradientLikeFlow (D := I → ℝ) f,
        (∀ x, mfderiv (J (I → ℝ)) R f x (G.field x) = mfderiv (J (I → ℝ)) R f x (A.field x)) ∧
        (∀ x, f x ∉ Icc a₁ a₂ → G.field x = A.field x) ∧
        (∀ (x : N) p, Tendsto (fun t => G.flow (x.val, t)) atTop (𝓝 p) ↔
          Tendsto (fun t => A.flow (x.val, t)) atTop (𝓝 p)) ∧
        ∀ x q, q ∈ Q → ¬ Tendsto (fun t => G.flow ((e x).val, t)) atBot (𝓝 q) := by
  classical
  dsimp only
  let N := {x : M // f x = b}
  let := L.chartedSpace
  let := L.isManifold
  intro e he
  have hbL : l < b := hl.trans (ha₀.trans (ha₁.trans ha₂))
  have hb' : b ∈ Ioo l u := ⟨hbL, hb⟩
  have hLevel : IsCompact {z : M | f z = b} :=
    hK.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
      (fun z hz => by
        change f z ∈ Icc l u
        rw [show f z = b from hz]
        exact Ioo_subset_Icc_self hb')
  let : CompactSpace N := isCompact_iff_compactSpace.mp hLevel
  let K : Opens M := ⟨f ⁻¹' Ioo l u, isOpen_Ioo.preimage hf.continuous⟩
  obtain ⟨C, τ, hCS, hCT, hC, hCi, hτ, hOrbit, hHeight, _, hCenter⟩ :=
    exists_regularBand_orbitChart f hf A.field A.smooth_field A.flow A.smooth_flow
      A.flow_zero A.integral_curve A.flow_add A.nonnegative_height hK hPos hb' L
  choose n hn B j hj hCover using fun q => hSheets q K
  let B' (i : Q × ℕ) := B i.1 i.2
  let j' (i : Q × ℕ) (y : B' i) : N × ℝ := C.symm (j i.1 i.2 y).val
  have hJ (i : Q × ℕ) : ContMDiff (J (Euc (n i.1))) ((J (Fin d → ℝ)).prod R) ∞ (j' i) :=
    hCi.comp_contMDiff (contMDiff_subtype_val.comp (hj i.1 i.2)) (fun y => hCT.symm ▸ (show (j i.1 i.2 y).val ∈ f ⁻¹' Ioo l u from (j i.1 i.2 y).property))
  obtain ⟨H, hHS, hHT, hH, hHi, hTime, hH₀, height, hHeight', hAvoid⟩ :=
    exists_compact_slice_isotopy_avoiding_countable_cylinder_images e he (hbL.trans hb)
      (fun i : Q × ℕ => n i.1) B' j' hJ
      (fun i => by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hn i.1)
  have hOldAvoid (x : P) (q : Q) : ¬ Tendsto (fun t => A.flow ((H (e x, 1)).1.val, t)) atBot (𝓝 q.val) := by
    intro hLim
    let z : N × ℝ := ((H (e x, 1)).1, height)
    have hz : z ∈ C.source := hCS.symm ▸ ⟨mem_univ _, hHeight'⟩
    let y : K := ⟨C z, show C z ∈ f ⁻¹' Ioo l u from hCT ▸ C.map_source hz⟩
    have hHit : Tendsto (fun t => A.flow (y.val, t)) atBot (𝓝 q.val) := by
      change Tendsto (fun t => A.flow (C z, t)) atBot (𝓝 q.val)
      rw [hOrbit]
      exact tendsto_atBot_orbit_of_time_shift A.flow A.flow_add hLim _
    have hy : y ∈ {w : K | Tendsto (fun t => A.flow (w.val, t)) atBot (𝓝 q.val)} := hHit
    rw [hCover q] at hy
    obtain ⟨k, w, hw⟩ := mem_iUnion.mp hy
    have heq : C.symm (j q k w).val = z := (congrArg (C.symm ∘ Subtype.val) hw).trans (C.left_inv hz)
    exact hAvoid x (q, k) w heq.symm
  have hInv₀ (x : N) : H.symm (x, 0) = (x, 0) := by
    have hSrc : (x, (0 : ℝ)) ∈ H.source := hHS.symm ▸ ⟨mem_univ _, by norm_num⟩
    have he := H.left_inv hSrc
    rwa [hH₀] at he
  obtain ⟨V, Ψ, hV, hΨ, hΨ₀, hΨFlow, hΨAdd, hSlope, hEq, hBack, hForw⟩ :=
    exists_gradientFlow_realizing_level_isotopy f hf A.field A.smooth_field A.compact_support A.zero_off_support
      A.flow A.smooth_flow A.flow_zero A.integral_curve A.flow_add A.nonnegative_height hl ha₀ ha₁ ha₂ hb
      hK hPos L H.symm (hHT.trans hHS) hHT.symm hHi hH
      (fun z hz => parameter_eq_symm_of_preserved H hTime hz) hInv₀
  let support := A.support ∪ f ⁻¹' Icc a₁ a₂
  have hSupport : IsCompact support := A.compact_support.union
    (hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc (hl.trans ha₀).le (ha₂.trans hb).le)))
  have hOff (x : M) (hx : x ∉ support) : V x = 0 :=
    (hEq x (fun h => hx (Or.inr h))).trans (A.zero_off_support x (fun h => hx (Or.inl h)))
  let G : CompactGradientLikeFlow (D := I → ℝ) f :=
    ⟨V, Ψ, support, hSupport, hOff, hV, hΨ, hΨ₀, hΨFlow, hΨAdd,
      fun x => (hSlope x).symm ▸ A.nonnegative_height x⟩
  refine ⟨G, hSlope, hEq, hForw, fun x q hq hLim => hOldAvoid x ⟨q, hq⟩ ?_⟩
  have hx : (e x, (1 : ℝ)) ∈ H.source := hHS.symm ▸ ⟨mem_univ _, by norm_num⟩
  have hPair : H (e x, 1) = ((H (e x, 1)).1, 1) := Prod.ext rfl (hTime _ hx)
  have hInv : (H.symm ((H (e x, 1)).1, 1)).1 = e x :=
    congrArg Prod.fst (hPair ▸ H.left_inv hx)
  exact (hBack (H (e x, 1)).1 q).mp (hInv.symm ▸ hLim)

end

end Uniruledness.AbelianCover

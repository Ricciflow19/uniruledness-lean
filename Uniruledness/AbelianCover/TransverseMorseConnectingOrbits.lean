import Uniruledness.AbelianCover.MorseLevelIsotopyRealization

/-! The transverse perturbation of the connecting spheres
is realized by an actual gradient-like flow on the
bordism, with modifications confined to a regular strip. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M D D' P Q : Type}
  [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ, D) ∞ P]
  [CompactSpace P] [SecondCountableTopology P]
  [TopologicalSpace Q] [ChartedSpace D' Q] [IsManifold 𝓘(ℝ, D') ∞ Q]
  [CompactSpace Q] [SecondCountableTopology Q]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 8500000 in
/-- When the sum of the connecting sphere dimensions is
at most the level dimension, a modification of the gradient field in a
lower regular strip makes their intersection transverse
in the actual regular level. The intersection still
parametrizes precisely the connecting trajectories. -/
theorem exists_gradientFlow_with_transverse_connecting_orbits
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model (I → ℝ)) x)
    (hW : ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hOff : ∀ x ∉ K₀, W x = 0)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model (I → ℝ)) R f x (W x))
    {l u a₀ a₁ a₂ b : ℝ} (hl : l < a₀) (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂)
    (ha₂ : a₂ < b) (hb : b < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f x (W x))
    [Nonempty {x : M // f x = b}] {d : ℕ} (A : RegularLevelAtlas (I := I) f b d)
    (hDim : finrank ℝ D + finrank ℝ D' ≤ d) (p q : M) :
    let N := {x : M // f x = b}
    letI := A.chartedSpace
    ∀ (e : P → N) (j : Q → N),
      ContMDiff (Model D) (Model (Fin d → ℝ)) ∞ e →
      ContMDiff (Model D') (Model (Fin d → ℝ)) ∞ j →
      IsClosedEmbedding e →
      (∀ x : N, x ∈ range e ↔ Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p)) →
      (∀ x : N, x ∈ range j ↔ Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q)) →
      ∃ (V : ∀ x : M, TangentSpace (Model (I → ℝ)) x) (Ψ : M × ℝ → M) (e₁ : P → N),
        ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
          (fun x => TotalSpace.mk' (I → ℝ) x (V x)) ∧
        ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Ψ ∧
        (∀ x, Ψ (x, 0) = x) ∧
        (∀ x, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Ψ (x, t)) V) ∧
        (∀ x s t, Ψ (x, s + t) = Ψ (Ψ (x, s), t)) ∧
        (∀ x, mfderiv (Model (I → ℝ)) R f x (V x) = mfderiv (Model (I → ℝ)) R f x (W x)) ∧
        (∀ x, f x ∉ Icc a₁ a₂ → V x = W x) ∧
        (∀ x y, e₁ x = j y → IsTransverseIntersectionAt (D := D) (D' := D') (F := Fin d → ℝ) e₁ j x y) ∧
        (range e₁ ∩ range j).Finite ∧
        ContMDiff (Model D) (Model (Fin d → ℝ)) ∞ e₁ ∧ IsClosedEmbedding e₁ ∧
        range e₁ = {x : N | Tendsto (fun t => Ψ (x.val, t)) atBot (𝓝 p)} ∧
        range j = {x : N | Tendsto (fun t => Ψ (x.val, t)) atTop (𝓝 q)} ∧
        range e₁ ∩ range j =
          {x : N | Tendsto (fun t => Ψ (x.val, t)) atBot (𝓝 p) ∧
            Tendsto (fun t => Ψ (x.val, t)) atTop (𝓝 q)} := by
  dsimp only
  let N := {x : M // f x = b}
  let := A.chartedSpace
  let := A.isManifold
  intro e j he hj heEmb hELimit hJLimit
  have hLb : l < b := hl.trans (ha₀.trans (ha₁.trans ha₂))
  have hLevel : IsCompact {x : M | f x = b} := hK.of_isClosed_subset
    (isClosed_eq hf.continuous continuous_const)
    (fun x hx => by
      change f x ∈ Icc l u
      rw [show f x = b from hx]
      exact ⟨hLb.le, hb.le⟩)
  let : CompactSpace N := isCompact_iff_compactSpace.mp hLevel
  have hDIM : finrank ℝ D + finrank ℝ D' ≤ finrank ℝ (Fin d → ℝ) :=
    hDim.trans_eq (Module.finrank_fin_fun (R := ℝ) (n := d)).symm
  obtain ⟨S, hSrc, hTgt, hS, hSi, hTime, hS₀, hTrans, hFinite⟩ :=
    exists_transverse_intersection_after_compact_ambient_isotopy_of_finrank_le e j he hj hDIM
  obtain ⟨V, Ψ, hV, hΨ, hZero', hFlow', hAdd', hSlope, hMatch, hBack, hForth⟩ :=
    exists_gradientFlow_realizing_level_isotopy f hf W hW hK₀ hOff Φ hΦ hZero hFlow hAdd hNonneg
      hl ha₀ ha₁ ha₂ hb hK hPos A S hSrc hTgt hS hSi hTime hS₀
  have hOne : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hOneS (x : N) : (x, 1) ∈ S.source := hSrc.symm ▸ ⟨mem_univ _, hOne⟩
  let R₁ := diffeomorphSliceOfParameterFamily S hS hSi hTime 1 hOneS (fun x => hTgt.symm ▸ hOneS x)
  let e₁ (x : P) := (S (e x, 1)).1
  have hELimit' (x : N) : x ∈ range e₁ ↔ Tendsto (fun t => Ψ (x.val, t)) atBot (𝓝 p) := by
    constructor
    · rintro ⟨y, rfl⟩
      exact (hBack (e y) p).mpr ((hELimit (e y)).mp (mem_range_self y))
    · intro hx
      obtain ⟨y, rfl⟩ := R₁.surjective x
      have hOrig := (hBack y p).mp hx
      obtain ⟨z, hz⟩ := (hELimit y).mpr hOrig
      exact ⟨z, congrArg R₁ hz⟩
  have hJLimit' (x : N) : x ∈ range j ↔ Tendsto (fun t => Ψ (x.val, t)) atTop (𝓝 q) :=
    (hJLimit x).trans (hForth x q).symm
  have he₁ : ContMDiff (Model D) (Model (Fin d → ℝ)) ∞ e₁ := R₁.contMDiff.comp he
  have he₁Emb : IsClosedEmbedding e₁ := R₁.toHomeomorph.isClosedEmbedding.comp heEmb
  refine ⟨V, Ψ, e₁, hV, hΨ, hZero', hFlow', hAdd', hSlope, hMatch, hTrans, hFinite,
    he₁, he₁Emb, Set.ext hELimit', Set.ext hJLimit', ?_⟩
  ext x
  exact and_congr (hELimit' x) (hJLimit' x)

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.NativeTubeNormalFrameSmoothness
import Uniruledness.AbelianCover.PositiveNormalTubeComparison

/-! Recover a smooth orthonormal normal framing from an arbitrary smooth tube. -/

namespace Uniruledness.AbelianCover

open Bundle Function Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

universe u

variable {I J E V M : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev TubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (𝓡 m).prod (Model V)
private abbrev Metric :=
  ContMDiffRiemannianMetric (Model (I → ℝ)) ∞ (I → ℝ) (TangentSpace (M := M) (Model (I → ℝ)))

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem nativeTubeDerivative_horizontal (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T T.source)
    (p : Sphere E) (hp : (p, 0) ∈ T.source) (u : Euc m) :
    nativeTubeDerivative (I := I) T p (u, 0) =
      mfderiv (𝓡 m) (Model (I → ℝ)) (fun q : Sphere E => T (q, 0)) p u := by
  have h₁ : HasMFDerivAt (𝓡 m) (𝓡 m) (id : Sphere E → Sphere E) p
      (ContinuousLinearMap.id ℝ (Euc m)) := hasMFDerivAt_id p
  have h₂ : HasMFDerivAt (𝓡 m) (Model V) (fun _ : Sphere E => (0 : V)) p 0 :=
    hasMFDerivAt_const 0 p
  have h₃ := ((hT.contMDiffAt (T.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := HasMFDerivAt.comp p h₃ (h₁.prodMk h₂)
  exact (congrArg (fun A : Euc m →L[ℝ] (I → ℝ) => A u) h.mfderiv).symm

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
private theorem nativeTubeDerivative_vertical (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T T.source)
    (p : Sphere E) (hp : (p, 0) ∈ T.source) (v : V) :
    nativeTubeDerivative (I := I) (m := m) T p (0, v) =
      mfderiv (Model V) (Model (I → ℝ)) (fun w : V => T (p, w)) 0 v := by
  have h₁ : HasMFDerivAt (Model V) (𝓡 m) (fun _ : V => p) (0 : V) 0 :=
    hasMFDerivAt_const p 0
  have h₂ : HasMFDerivAt (Model V) (Model V) (id : V → V) (0 : V)
      (ContinuousLinearMap.id ℝ V) := hasMFDerivAt_id 0
  have h₃ := ((hT.contMDiffAt (T.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := HasMFDerivAt.comp (0 : V) h₃ (h₁.prodMk h₂)
  exact (congrArg (fun A : V →L[ℝ] (I → ℝ) => A v) h.mfderiv).symm

set_option maxHeartbeats 4000000 in
/-- The center of a smooth tube is a framed sphere for the ambient
metric, after orthogonally projecting and normalizing its vertical
framing. -/
def FramedSphereNormalEmbedding.ofTube (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (I → ℝ)) (TubeModel m V) ∞ T.symm T.target)
    (hZero : ∀ p : Sphere E, (p, 0) ∈ T.source)
    (b : (J → ℝ) ≃L[ℝ] V) (hb : ∀ v w, ⟪b v, b w⟫_ℝ = v ⬝ᵥ w) :
    FramedSphereNormalEmbedding G E V m where
  embedding p := T (p, 0)
  injective := fun p q h => congrArg (Prod.fst : Sphere E × V → Sphere E) (T.injOn (hZero p) (hZero q) h)
  smooth := fun p => (hT.contMDiffAt (T.open_source.mem_nhds (hZero p))).comp p
    (contMDiffAt_id.prodMk contMDiffAt_const)
  immersion := by
    intro p u w h
    have hEq := (nativeTubeDerivative_horizontal (m := m) T hT p (hZero p) u).trans
      (h.trans (nativeTubeDerivative_horizontal (m := m) T hT p (hZero p) w).symm)
    exact congrArg (Prod.fst : Euc m × V → Euc m)
      (nativeTubeDerivative_injective (I := I) (m := m) T hT hTi p (hZero p) hEq)
  normal := nativeTubeNormalFrame (m := m) G T b
  orthonormal := fun p v w => nativeTubeNormalFrame_orthonormal G T b hb p
    (nativeTubeGram_posDef G T hT hTi b p (hZero p)) v w
  orthogonal := by
    intro p v u
    rw [← nativeTubeDerivative_horizontal (m := m) T hT p (hZero p) u, G.symm]
    exact nativeTubeNormalFrame_orthogonal G T b p (nativeTubeGram_posDef G T hT hTi b p (hZero p)) u v
  normal_smooth := nativeTubeNormalFrame_smooth G T hT hTi hZero b

variable [T2Space M] [CompactSpace M]

set_option maxHeartbeats 5700000 in
/-- A tube built with the normalized normal frame of another tube is
carried to that tube by an ambient diffeomorphism on a smaller disk. -/
theorem exists_ambientDiffeomorph_align_nativeFrameTube
    (G : Metric (I := I) (M := M))
    (T₀ T₁ : OpenPartialHomeomorph (Sphere E × V) M)
    (hT₀ : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model (I → ℝ)) (TubeModel m V) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model (I → ℝ)) (TubeModel m V) ∞ T₁.symm T₁.target)
    (hS₀ : ∀ p : Sphere E, (p, 0) ∈ T₀.source)
    (hS₁ : ∀ p : Sphere E, (p, 0) ∈ T₁.source)
    (hZero : ∀ p : Sphere E, T₀ (p, 0) = T₁ (p, 0))
    (p₀ : Sphere E) (b : (J → ℝ) ≃L[ℝ] V)
    (hFrame : ∀ p : Sphere E,
      (mfderiv (Model V) (Model (I → ℝ)) (fun v => T₁ (p, v)) 0 : V →L[ℝ] (I → ℝ)) =
        nativeTubeNormalFrame (m := m) G T₀ b p) :
    ∃ r > 0, ∃ D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M,
      ∀ (p : Sphere E) (v : V), ‖v‖ ≤ r → D (T₁ (p, v)) = T₀ (p, v) := by
  let P (p : Sphere E) := nativeTubeGram (m := m) G T₀ b p
  let N (p : Sphere E) :=
    gramNormalization (blockMetricNormalGram (P p).toBlocks₁₁ (P p).toBlocks₁₂ (P p).toBlocks₂₂)
  have hN (p : Sphere E) : (N p).PosDef := by
    have hP : (P p).PosDef := nativeTubeGram_posDef G T₀ hT₀ hTi₀ b p (hS₀ p)
    have hHermitian := hP.isHermitian.eq
    apply gramNormalization_posDef
    apply blockMetricNormalGram_posDef
    rw [← fromBlocks_toBlocks (P p)] at hP
    have hB : (P p).toBlocks₁₂ᴴ = (P p).toBlocks₂₁ := by
      ext i j
      exact congrFun (congrFun
        hHermitian
        (Sum.inr i)) (Sum.inl j)
    rwa [hB]
  apply exists_ambientDiffeomorph_align_positiveNormalDerivative T₀ T₁ hT₀ hTi₀ hT₁ hTi₁
    hS₀ hS₁ hZero p₀ b N hN
  intro p u v
  obtain ⟨w, hw⟩ := nativeTubeNormalFrame_verticalGraph (m := m) G T₀ b p v
  let A₀ : (Euc m × V) →L[ℝ] (I → ℝ) := nativeTubeDerivative (I := I) T₀ p
  let A₁ : (Euc m × V) →L[ℝ] (I → ℝ) := nativeTubeDerivative (I := I) T₁ p
  have hH : A₁ (u, 0) = A₀ (u, 0) := by
    change nativeTubeDerivative T₁ p (u, 0) = nativeTubeDerivative T₀ p (u, 0)
    rw [nativeTubeDerivative_horizontal (m := m) T₁ hT₁ p (hS₁ p),
      nativeTubeDerivative_horizontal (m := m) T₀ hT₀ p (hS₀ p)]
    have hEq : (fun q : Sphere E => T₁ (q, 0)) = fun q : Sphere E => T₀ (q, 0) :=
      funext fun q => (hZero q).symm
    exact congrArg (fun f : Sphere E → M => mfderiv (𝓡 m) (Model (I → ℝ)) f p u) hEq
  have hV : A₁ (0, v) = A₀ (w, b (N p *ᵥ b.symm v)) := by
    change nativeTubeDerivative T₁ p (0, v) = _
    rw [nativeTubeDerivative_vertical T₁ hT₁ p (hS₁ p) v]
    have h := congrArg (fun L : V →L[ℝ] (I → ℝ) => L v) (hFrame p)
    exact h.trans hw
  refine ⟨u + w, ?_⟩
  change A₁ (u, v) = A₀ (u + w, b (N p *ᵥ b.symm v))
  calc
    _ = A₁ (u, 0) + A₁ (0, v) := by rw [← map_add]; congr 1 <;> simp
    _ = A₀ (u, 0) + A₀ (w, b (N p *ᵥ b.symm v)) := by rw [hH, hV]
    _ = _ := by rw [← map_add]; congr 1 <;> simp

end

end Uniruledness.AbelianCover

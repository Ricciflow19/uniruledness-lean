import Uniruledness.AbelianCover.BlockNormalFrameCovariance
import Uniruledness.AbelianCover.FramedSphereNormalEmbedding
import Uniruledness.AbelianCover.RiemannianProductSelfModel

/-! Orthogonalize the vertical vectors of a native framed tube. -/

namespace Uniruledness.AbelianCover

open Bundle Function Matrix Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

universe u

variable {I J E V M : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Model (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Metric :=
  ContMDiffRiemannianMetric (Model (I → ℝ)) ∞ (I → ℝ) (TangentSpace (M := M) (Model (I → ℝ)))

private abbrev TubeModel (m : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (𝓡 m).prod (Model V)

private def baseBasis (m : ℕ) : (Fin m → ℝ) ≃L[ℝ] Euc m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm

private def tubeBasis (b : (J → ℝ) ≃L[ℝ] V) (m : ℕ) :
    (Fin m ⊕ J → ℝ) ≃L[ℝ] (Euc m × V) :=
  realProductCoordinateBasis (baseBasis m) b

/-- The native differential of a tube along the center of each fiber. -/
def nativeTubeDerivative (T : OpenPartialHomeomorph (Sphere E × V) M) (p : Sphere E) :
    (Euc m × V) →L[ℝ] TangentSpace (Model (I → ℝ)) (T (p, 0)) :=
  mfderiv (TubeModel m V) (Model (I → ℝ)) T (p, 0)

private def tubeTangentBilin (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (a : (Fin m → ℝ) ≃L[ℝ] Euc m) (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) :
    LinearMap.BilinForm ℝ (Fin m ⊕ J → ℝ) :=
  let L := (nativeTubeDerivative (I := I) (m := m) T p).comp (realProductCoordinateBasis a b).toContinuousLinearMap
  letI := (tangentSpaceCastModel (I := Model (I → ℝ)) (T (p, 0))).isNormableSpace
  let h := (G.inner (T (p, 0))).bilinearComp L L
  LinearMap.mk₂ ℝ (fun x y => h x y)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- The Gram matrix along the zero section in given horizontal and
vertical bases of the tube. -/
def nativeTubeGramWithBasis (G : Metric (I := I) (M := M)) (T : OpenPartialHomeomorph (Sphere E × V) M)
    (a : (Fin m → ℝ) ≃L[ℝ] Euc m) (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) :
    Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ :=
  (tubeTangentBilin G T a b p).toMatrix'

/-- The Gram matrix of the tube in its standard horizontal basis. -/
def nativeTubeGram (G : Metric (I := I) (M := M)) (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ :=
  nativeTubeGramWithBasis G T (baseBasis m) b p

theorem nativeTubeGramWithBasis_pair (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (a : (Fin m → ℝ) ≃L[ℝ] Euc m) (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) (v w : Fin m ⊕ J → ℝ) :
    v ⬝ᵥ (nativeTubeGramWithBasis G T a b p *ᵥ w) =
      G.inner (T (p, 0)) (nativeTubeDerivative T p (realProductCoordinateBasis a b v))
        (nativeTubeDerivative T p (realProductCoordinateBasis a b w)) := by
  rw [nativeTubeGramWithBasis, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  rfl

theorem nativeTubeGram_pair (G : Metric (I := I) (M := M)) (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) (v w : Fin m ⊕ J → ℝ) :
    v ⬝ᵥ (nativeTubeGram (m := m) G T b p *ᵥ w) =
      G.inner (T (p, 0)) (nativeTubeDerivative T p (tubeBasis b m v))
        (nativeTubeDerivative T p (tubeBasis b m w)) := by
  exact nativeTubeGramWithBasis_pair G T (baseBasis m) b p v w

theorem nativeTubeDerivative_injective (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (I → ℝ)) (TubeModel m V) ∞ T.symm T.target)
    (p : Sphere E) (hp : (p, 0) ∈ T.source) : Injective (nativeTubeDerivative (I := I) (m := m) T p) := by
  let D : PartialDiffeomorph (TubeModel m V) (Model (I → ℝ)) (Sphere E × V) M ∞ :=
    { toPartialEquiv := T.toPartialEquiv, open_source := T.open_source, open_target := T.open_target
      contMDiffOn_toFun := hT, contMDiffOn_invFun := hTi }
  obtain ⟨L, hL⟩ := (D.isLocalDiffeomorphAt _ _ _ hp).isInvertible_mfderiv (by simp)
  let K : (Euc m × V) ≃L[ℝ] (I → ℝ) := L
  have hEq : (K : (Euc m × V) →L[ℝ] (I → ℝ)) = nativeTubeDerivative (I := I) (m := m) T p := hL
  rw [← hEq]
  exact K.injective

/-- The Gram matrix of an actual smooth tubular embedding is positive
definite at its zero section. -/
theorem nativeTubeGramWithBasis_posDef (G : Metric (I := I) (M := M)) (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (I → ℝ)) (TubeModel m V) ∞ T.symm T.target)
    (a : (Fin m → ℝ) ≃L[ℝ] Euc m) (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) (hp : (p, 0) ∈ T.source) :
    (nativeTubeGramWithBasis G T a b p).PosDef := by
  let D := nativeTubeDerivative (I := I) (m := m) T p
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change nativeTubeGramWithBasis G T a b p j i = nativeTubeGramWithBasis G T a b p i j
    simp only [nativeTubeGramWithBasis, LinearMap.BilinForm.toMatrix'_apply]
    exact G.symm (T (p, 0)) _ _
  · intro v hv
    have hD := (nativeTubeDerivative_injective T hT hTi p hp).comp (realProductCoordinateBasis a b).injective
    have hV : D (realProductCoordinateBasis a b v) ≠ 0 := by
      intro h
      have hZero : (D ∘ realProductCoordinateBasis a b) 0 = 0 := by simp
      exact hv (hD (h.trans hZero.symm))
    simp only [star_trivial]
    rw [nativeTubeGramWithBasis_pair]
    exact G.pos (T (p, 0)) _ hV

/-- The standard-coordinate Gram matrix is positive along the zero section. -/
theorem nativeTubeGram_posDef (G : Metric (I := I) (M := M)) (T : OpenPartialHomeomorph (Sphere E × V) M)
    (hT : ContMDiffOn (TubeModel m V) (Model (I → ℝ)) ∞ T T.source)
    (hTi : ContMDiffOn (Model (I → ℝ)) (TubeModel m V) ∞ T.symm T.target)
    (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) (hp : (p, 0) ∈ T.source) :
    (nativeTubeGram (m := m) G T b p).PosDef :=
  nativeTubeGramWithBasis_posDef G T hT hTi (baseBasis m) b p hp

/-- The normal vectors obtained by projection and Gram normalization
in the prescribed coordinate bases of the tube. -/
def nativeTubeNormalFrameWithBasis (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (a : (Fin m → ℝ) ≃L[ℝ] Euc m) (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) :
    V →L[ℝ] TangentSpace (Model (I → ℝ)) (T (p, 0)) :=
  let P := nativeTubeGramWithBasis G T a b p
  let Q := blockMetricOrthonormalFrameCLM P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂
  let L := (realProductCoordinateBasis a b).toContinuousLinearMap
  (nativeTubeDerivative (I := I) (m := m) T p).comp (L.comp (Q.comp b.symm.toContinuousLinearMap))

/-- The native normal frame using the standard horizontal basis. -/
def nativeTubeNormalFrame (G : Metric (I := I) (M := M)) (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) :
    V →L[ℝ] TangentSpace (Model (I → ℝ)) (T (p, 0)) :=
  nativeTubeNormalFrameWithBasis G T (baseBasis m) b p

private theorem gram_fromBlocks {P : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ} (hP : P.IsHermitian) :
    fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ = P := by
  have hB : P.toBlocks₁₂ᴴ = P.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun hP.eq (Sum.inr i)) (Sum.inl j)
  rw [hB, fromBlocks_toBlocks]

/-- The native normal frame is orthonormal when its fixed vertical
basis identifies the Euclidean inner product with the coordinate dot product. -/
theorem nativeTubeNormalFrame_orthonormal (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (hb : ∀ v w, ⟪b v, b w⟫_ℝ = v ⬝ᵥ w)
    (p : Sphere E) (hp : (nativeTubeGram (m := m) G T b p).PosDef) (v w : V) :
    G.inner (T (p, 0)) ((nativeTubeNormalFrame (m := m) G T b p) v)
      ((nativeTubeNormalFrame (m := m) G T b p) w) = ⟪v, w⟫_ℝ := by
  let P := nativeTubeGram (m := m) G T b p
  let u := blockMetricOrthonormalFrame P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ (b.symm v)
  let z := blockMetricOrthonormalFrame P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ (b.symm w)
  have hB := gram_fromBlocks hp.isHermitian
  have hPair := blockMetricOrthonormalFrame_pairing P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂
    (hB.symm ▸ hp) (b.symm v) (b.symm w)
  rw [hB] at hPair
  change G.inner (T (p, 0)) (nativeTubeDerivative T p (tubeBasis b m u))
    (nativeTubeDerivative T p (tubeBasis b m z)) = _
  rw [← nativeTubeGram_pair, show u ⬝ᵥ (P *ᵥ z) = _ from hPair,
    ← hb, b.apply_symm_apply, b.apply_symm_apply]

/-- The native normal frame is orthogonal to the differential of
the horizontal directions of the tube. -/
theorem nativeTubeNormalFrame_orthogonal (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E)
    (hp : (nativeTubeGram (m := m) G T b p).PosDef) (u : Euc m) (v : V) :
    G.inner (T (p, 0)) (nativeTubeDerivative T p (u, 0)) ((nativeTubeNormalFrame (m := m) G T b p) v) = 0 := by
  let P := nativeTubeGram (m := m) G T b p
  let x := Sum.elim ((baseBasis m).symm u) (0 : J → ℝ)
  let z := blockMetricOrthonormalFrame P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ (b.symm v)
  have hx : tubeBasis b m x = (u, 0) := by
    change (baseBasis m ((baseBasis m).symm u), b 0) = (u, 0)
    rw [ContinuousLinearEquiv.apply_symm_apply, map_zero]
  have hA : P.toBlocks₁₁.PosDef := hp.submatrix Sum.inl_injective
  have hDet := (Matrix.isUnit_iff_isUnit_det P.toBlocks₁₁).mp hA.isUnit
  have h := blockMetricOrthonormalFrame_orthogonal P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ hDet
    ((baseBasis m).symm u) (b.symm v)
  rw [gram_fromBlocks hp.isHermitian] at h
  change G.inner (T (p, 0)) (nativeTubeDerivative T p (u, 0)) (nativeTubeDerivative T p (tubeBasis b m z)) = 0
  rw [← hx, ← nativeTubeGram_pair]
  exact h

set_option maxHeartbeats 5500000 in
/-- A horizontal change of basis does not change the actual normal
vectors in the ambient tangent space. -/
theorem nativeTubeNormalFrameWithBasis_eq (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (a : (Fin m → ℝ) ≃L[ℝ] Euc m) (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E)
    (hp : (nativeTubeGram (m := m) G T b p).PosDef) :
    nativeTubeNormalFrameWithBasis G T a b p = nativeTubeNormalFrame (m := m) G T b p := by
  let L := a.trans (baseBasis m).symm
  let U := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  let R := horizontalCoordinateMatrix (J := J) U
  let P := nativeTubeGram (m := m) G T b p
  let Q := nativeTubeGramWithBasis G T a b p
  have hU (w : Fin m → ℝ) : U *ᵥ w = L w := LinearMap.toMatrix'_mulVec _ _
  have hUnit : IsUnit U := Matrix.mulVec_injective_iff_isUnit.mp
    (fun x y h => L.injective ((hU x).symm.trans (h.trans (hU y))))
  have hBasis (w : Fin m ⊕ J → ℝ) : realProductCoordinateBasis a b w = tubeBasis b m (R *ᵥ w) := by
    rw [horizontalCoordinateMatrix_mulVec]
    change (a (w ∘ Sum.inl), b (w ∘ Sum.inr)) =
      (baseBasis m (U *ᵥ (w ∘ Sum.inl)), b (w ∘ Sum.inr))
    rw [hU]
    exact Prod.ext ((baseBasis m).apply_symm_apply _).symm rfl
  have hQ : Q = Rᴴ * P * R := by
    have h (v w : Fin m ⊕ J → ℝ) : v ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ ((Rᴴ * P * R) *ᵥ w) := by
      rw [nativeTubeGramWithBasis_pair, hBasis, hBasis, ← nativeTubeGram_pair]
      symm
      rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    ext i j
    simpa only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] using h (Pi.single i 1) (Pi.single j 1)
  have hA : P.toBlocks₁₁.PosDef := hp.submatrix Sum.inl_injective
  have hDet := (Matrix.isUnit_iff_isUnit_det P.toBlocks₁₁).mp hA.isUnit
  have hBlock : fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ = P :=
    gram_fromBlocks hp.isHermitian
  apply ContinuousLinearMap.ext
  intro v
  let v₀ := b.symm v
  have hCov : R *ᵥ blockMetricOrthonormalFrame (Rᴴ * P * R).toBlocks₁₁
        (Rᴴ * P * R).toBlocks₁₂ (Rᴴ * P * R).toBlocks₂₂ v₀ =
      blockMetricOrthonormalFrame P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ v₀ := by
    have h := blockMetricOrthonormalFrame_covariant_horizontal U P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂
      hUnit hDet v₀
    dsimp only at h
    rw [hBlock] at h
    exact h
  change nativeTubeDerivative (I := I) T p (realProductCoordinateBasis a b
    (blockMetricOrthonormalFrame Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₂ v₀)) =
    nativeTubeDerivative (I := I) T p (tubeBasis b m
      (blockMetricOrthonormalFrame P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ v₀))
  rw [hBasis, hQ, hCov]

/-- In tubular coordinates the normalized normal frame has exactly
the positive Gram normalizer as its vertical block. -/
theorem nativeTubeNormalFrame_verticalGraph (G : Metric (I := I) (M := M))
    (T : OpenPartialHomeomorph (Sphere E × V) M)
    (b : (J → ℝ) ≃L[ℝ] V) (p : Sphere E) (v : V) :
    let P := nativeTubeGram (m := m) G T b p
    let N := gramNormalization (blockMetricNormalGram P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂)
    ∃ u : Euc m, (nativeTubeNormalFrame (m := m) G T b p) v =
      nativeTubeDerivative (I := I) T p (u, b (N *ᵥ b.symm v)) := by
  let P := nativeTubeGram (m := m) G T b p
  let w := gramNormalization (blockMetricNormalGram P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂) *ᵥ b.symm v
  refine ⟨baseBasis m (-((P.toBlocks₁₁⁻¹ * P.toBlocks₁₂) *ᵥ w)), ?_⟩
  rfl

end

end Uniruledness.AbelianCover

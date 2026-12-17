import Uniruledness.AbelianCover.RiemannianProductCoordinateMetric

/-! Read a native product metric with the self model of the product space. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold

noncomputable section

variable {I J E F M N : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ω M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ω N]

private abbrev NativeMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ω M] (n : ℕ∞ω) :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (TangentSpace (M := M) 𝓘(ℝ, E))

/-- Use the charted-space instance of the product with the self model. -/
@[instance_reducible]
def productSelfChartedSpace : ChartedSpace (E × F) (M × N) :=
  inferInstanceAs (ChartedSpace (ModelProd E F) (M × N))

theorem productSelf_isManifold :
    letI : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
    IsManifold 𝓘(ℝ, E × F) ω (M × N) := by
  let : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
  have h : IsManifold ((𝓘(ℝ, E)).prod (𝓘(ℝ, F))) ω (M × N) := IsManifold.prod M N
  rw [modelWithCornersSelf_prod]
  exact h

local instance : ChartedSpace (E × F) (M × N) := productSelfChartedSpace

private def productRiemannianMetricOfModelEq {n : ℕ∞ω}
    (K : ModelWithCorners ℝ (E × F) (E × F)) [IsManifold K 1 (M × N)]
    (hK : K = (𝓘(ℝ, E)).prod (𝓘(ℝ, F))) (g : NativeMetric E M n) (h : NativeMetric F N n) :
    ContMDiffRiemannianMetric K n (E × F) (TangentSpace (M := M × N) K) := by
  subst K
  exact productRiemannianMetric g h

private theorem productRiemannianMetricOfModelEq_inner_apply {n : ℕ∞ω}
    (K : ModelWithCorners ℝ (E × F) (E × F)) [IsManifold K 1 (M × N)]
    (hK : K = (𝓘(ℝ, E)).prod (𝓘(ℝ, F))) (g : NativeMetric E M n) (h : NativeMetric F N n)
    (p : M × N) (u w : E × F) :
    (productRiemannianMetricOfModelEq K hK g h).inner p u w =
      g.inner p.1 u.1 w.1 + h.inner p.2 u.2 w.2 := by
  subst K
  exact productRiemannianMetric_inner_apply g h p u w

private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

private theorem productRiemannianMetricOfModelEq_form {n : ℕ∞ω}
    (K : ModelWithCorners ℝ (E × F) (E × F)) [IsManifold K 1 (M × N)]
    (hK : K = (𝓘(ℝ, E)).prod (𝓘(ℝ, F))) (g : NativeMetric E M n) (h : NativeMetric F N n)
    (p q : M × N) :
    let I' := (𝓘(ℝ, E)).prod (𝓘(ℝ, F))
    (trivializationAt (Form (E × F))
      (fun x : M × N => TangentSpace K x →L[ℝ] TangentSpace K x →L[ℝ] ℝ) p
        ⟨q, (productRiemannianMetricOfModelEq K hK g h).inner q⟩).2 =
    (trivializationAt (Form (E × F))
      (fun x : M × N => TangentSpace I' x →L[ℝ] TangentSpace I' x →L[ℝ] ℝ) p
        ⟨q, (productRiemannianMetric g h).inner q⟩).2 := by
  subst K
  rfl

/-- The product metric expressed with the self model on the product
of the two model vector spaces. Its tangent pairing is unchanged. -/
def productSelfRiemannianMetric {n : ℕ∞ω} (g : NativeMetric E M n) (h : NativeMetric F N n) :
    letI : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
    letI : IsManifold 𝓘(ℝ, E × F) ω (M × N) := productSelf_isManifold
    NativeMetric (E × F) (M × N) n := by
  let : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
  let : IsManifold 𝓘(ℝ, E × F) ω (M × N) := productSelf_isManifold
  exact productRiemannianMetricOfModelEq 𝓘(ℝ, E × F) modelWithCornersSelf_prod g h

theorem productSelfRiemannianMetric_inner_apply {n : ℕ∞ω} (g : NativeMetric E M n) (h : NativeMetric F N n)
    (p : M × N) (u w : E × F) :
    letI : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
    letI : IsManifold 𝓘(ℝ, E × F) ω (M × N) := productSelf_isManifold
    (productSelfRiemannianMetric g h).inner p u w = g.inner p.1 u.1 w.1 + h.inner p.2 u.2 w.2 := by
  let : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
  let : IsManifold 𝓘(ℝ, E × F) ω (M × N) := productSelf_isManifold
  exact productRiemannianMetricOfModelEq_inner_apply 𝓘(ℝ, E × F) modelWithCornersSelf_prod g h p u w

/-- Combine the two factor bases into the coefficient basis of a product. -/
def realProductCoordinateBasis (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) :
    (I ⊕ J → ℝ) ≃L[ℝ] (E × F) where
  toFun x := (e (firstCoordinateProjection x), f (secondCoordinateProjection x))
  invFun y := Sum.elim (e.symm y.1) (f.symm y.2)
  left_inv x := by
    change Sum.elim (e.symm (e (firstCoordinateProjection x))) (f.symm (f (secondCoordinateProjection x))) = x
    rw [e.symm_apply_apply, f.symm_apply_apply]
    exact Sum.elim_comp_inl_inr x
  right_inv y := by
    exact Prod.ext (e.apply_symm_apply y.1) (f.apply_symm_apply y.2)
  map_add' x y := Prod.ext (by simp only [map_add, Prod.fst_add]) (by simp only [map_add, Prod.snd_add])
  map_smul' c x := Prod.ext (by simp only [map_smul, RingHom.id_apply, Prod.smul_fst])
    (by simp only [map_smul, RingHom.id_apply, Prod.smul_snd])
  continuous_toFun := (e.continuous.comp firstCoordinateProjection.continuous).prodMk
    (f.continuous.comp secondCoordinateProjection.continuous)
  continuous_invFun := continuous_pi fun i => by
    rcases i with i | j
    · exact (continuous_apply i).comp (e.symm.continuous.comp continuous_fst)
    · exact (continuous_apply j).comp (f.symm.continuous.comp continuous_snd)

/-- Reading the self-model product metric in the combined basis gives
the same product coefficient matrix. -/
theorem productSelfRiemannianMetric_coordinateMatrix {n : ℕ∞ω}
    (g : NativeMetric E M n) (h : NativeMetric F N n)
    (p : M × N) (e : (I → ℝ) ≃L[ℝ] E) (f : (J → ℝ) ≃L[ℝ] F) (z : I ⊕ J → ℝ) :
    letI : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
    letI : IsManifold 𝓘(ℝ, E × F) ω (M × N) := productSelf_isManifold
    riemannianMetricCoordinateMatrix (productSelfRiemannianMetric g h) p (realProductCoordinateBasis e f) z =
      riemannianProductMetricCoordinateMatrix g h p e f z := by
  let : ChartedSpace (E × F) (M × N) := productSelfChartedSpace
  let : IsManifold 𝓘(ℝ, E × F) ω (M × N) := productSelf_isManifold
  ext i j
  rw [riemannianMetricCoordinateMatrix_apply]
  simp only [tangentMetricChartForm, riemannianProductMetricCoordinateMatrix, productSelfRiemannianMetric]
  rw [productRiemannianMetricOfModelEq_form]
  rfl

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.CubeHomotopyAvoidPoint
import Mathlib.Topology.Homotopy.Basic

/-! Relative cube maps and homotopies may be kept in the
complement of a point when the parameter dimension is low. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev Cube (d : ℕ) := Fin d → I
private abbrev Punctured {M : Type} (p : M) := ↥(({p} : Set M)ᶜ)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] {p : M}

set_option maxHeartbeats 5000000 in
/-- A cube map can avoid a puncture while fixing any compact
parameter subset whose image already misses the puncture. -/
theorem exists_cube_map_to_puncture_homotopicRel
    (c : OpenPartialHomeomorph M (V n)) (hp : p ∈ c.source) (h₀ : c p = 0)
    {m : ℕ} (hmn : m < n)
    (f : C(Cube m, M)) {K : Set (Cube m)} (hK : IsCompact K) (hAvoid : ∀ x ∈ K, f x ≠ p) :
    ∃ g : C(Cube m, Punctured p), f.HomotopicRel ((ContinuousMap.subtypeVal _).comp g) K := by
  have hInv : c.symm (0 : V n) = p := h₀ ▸ c.left_inv hp
  have hTarget : (0 : V n) ∈ c.target := h₀ ▸ c.map_source hp
  have hpK : p ∈ (f '' K)ᶜ := fun ⟨x, hx, he⟩ => hAvoid x hx he
  have hImage : IsOpen (f '' K)ᶜ := (hK.image f.continuous).isClosed.isOpen_compl
  have hMem : c.symm ⁻¹' (f '' K)ᶜ ∈ 𝓝 (0 : V n) :=
    (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hTarget)).preimage_mem_nhds
      (hImage.mem_nhds (hInv.symm ▸ hpK))
  have hMem' := Filter.inter_mem (c.open_target.mem_nhds hTarget) hMem
  obtain ⟨r, hr, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hMem'
  have hSmall : closedBall (0 : V n) (3 * (r / 3)) ⊆ c.target ∩ c.symm ⁻¹' (f '' K)ᶜ := by
    convert hR using 2
    ring
  obtain ⟨H, hStart, hEnd, hFix⟩ := exists_cube_homotopy_avoiding_chart_center hmn c hp h₀
    (show 0 < r / 3 by positivity) (hSmall.trans inter_subset_left) f
  let g (x : Cube m) : Punctured p := ⟨H (1, x), hEnd x⟩
  let G : C(Cube m, Punctured p) :=
    ⟨g, (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨G, ⟨{ toHomotopy := ⟨H, hStart, fun _ => rfl⟩, prop' := ?_ }⟩⟩
  intro t x hx
  apply hFix x ?_ t
  rintro ⟨y, hy, he⟩
  have hy' : y ∈ closedBall (0 : V n) (3 * (r / 3)) :=
    closedBall_subset_closedBall (by linarith) hy
  exact (hSmall hy').2 ⟨x, hx, he.symm⟩

/-- The time interval times a cube is the next cube, with
time as the first coordinate. -/
def unitIntervalProdCubeHomeomorph (m : ℕ) : (I × Cube m) ≃ₜ Cube (m + 1) where
  toFun q := Fin.cons q.1 q.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv q := by simp
  right_inv x := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  continuous_toFun := Continuous.finCons (A := fun _ : Fin (m + 1) => I) continuous_fst continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

set_option maxHeartbeats 5000000 in
/-- A homotopy between cube maps in the punctured manifold
can be kept in the punctured manifold, relative to a closed
subset, provided the cube and time together have low dimension. -/
theorem homotopicRel_in_puncture_of_homotopicRel_in_ambient
    (c : OpenPartialHomeomorph M (V n)) (hp : p ∈ c.source) (h₀ : c p = 0)
    {m : ℕ} (hmn : m + 1 < n)
    {f g : C(Cube m, Punctured p)} {K : Set (Cube m)} (hK : IsClosed K)
    (h : ((ContinuousMap.subtypeVal _).comp f).HomotopicRel ((ContinuousMap.subtypeVal _).comp g) K) :
    f.HomotopicRel g K := by
  obtain ⟨H⟩ := h
  let e := unitIntervalProdCubeHomeomorph m
  let F : C(Cube (m + 1), M) := H.toHomotopy.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
  let T : Set (I × Cube m) := Prod.fst ⁻¹' ({0, 1} : Set I) ∪ Prod.snd ⁻¹' K
  have hEnds : IsClosed ({0, 1} : Set I) := isClosed_singleton.union isClosed_singleton
  have hT : IsCompact T :=
    ((hEnds.preimage continuous_fst).union (hK.preimage continuous_snd)).isCompact
  have hAvoidF (x : Cube (m + 1)) (hx : x ∈ e '' T) : F x ≠ p := by
    obtain ⟨q, hq, rfl⟩ := hx
    change H (e.symm (e q)) ≠ p
    rw [e.symm_apply_apply]
    rcases hq with hends | hSide
    · rcases (show q.1 = 0 ∨ q.1 = 1 from by simpa only [mem_preimage, mem_insert_iff, mem_singleton_iff] using hends) with hq | hq
      · have he : H q = (f q.2).val := by
          change H (q.1, q.2) = _
          rw [hq]
          exact H.apply_zero q.2
        exact he.symm ▸ (f q.2).property
      · have he : H q = (g q.2).val := by
          change H (q.1, q.2) = _
          rw [hq]
          exact H.apply_one q.2
        exact he.symm ▸ (g q.2).property
    · have he : H q = (f q.2).val := H.eq_fst q.1 hSide
      exact he.symm ▸ (f q.2).property
  obtain ⟨G, ⟨R⟩⟩ := exists_cube_map_to_puncture_homotopicRel c hp h₀ hmn F
    (hT.image e.continuous) hAvoidF
  let L := G.comp ⟨e, e.continuous⟩
  have hL (q : I × Cube m) (hq : q ∈ T) : (L q).val = H q := by
    have he := R.fst_eq_snd (mem_image_of_mem e hq)
    change H (e.symm (e q)) = (L q).val at he
    simpa only [e.symm_apply_apply] using he.symm
  refine ⟨{ toHomotopy := ⟨L, ?_, ?_⟩, prop' := ?_ }⟩
  · intro x
    apply Subtype.ext
    exact (hL (0, x) (Or.inl (by simp))).trans (H.apply_zero x)
  · intro x
    apply Subtype.ext
    exact (hL (1, x) (Or.inl (by simp))).trans (H.apply_one x)
  · intro t x hx
    apply Subtype.ext
    exact (hL (t, x) (Or.inr hx)).trans (H.eq_fst t hx)

end

end Uniruledness.AbelianCover

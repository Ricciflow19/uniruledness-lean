import Uniruledness.AbelianCover.MorseCompactCriticalPoints
import Uniruledness.AbelianCover.MorseRegularityParameterStability
import Uniruledness.AbelianCover.SmallDistinctValueShifts
import Uniruledness.AbelianCover.FramedTubeShrink

/-! For finitely many critical points in a compact set, cutoff
constant shifts separate the critical values, preserve their
Hessians, and introduce no new critical points in the set. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev J (n : ℕ) := 𝓘(ℝ, V n)
private abbrev R := 𝓘(ℝ, ℝ)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M] [IsManifold (J n) ∞ M]

private theorem preferredChart_germ_add_const
    {f g : M → ℝ} {x : M} {a : ℝ} (h : g =ᶠ[𝓝 x] fun y => f y + a) :
    g ∘ (chartAt (V n) x).symm =ᶠ[𝓝 (chartAt (V n) x x)]
      (fun y => (f ∘ (chartAt (V n) x).symm) y + a) := by
  let c := chartAt (V n) x
  have hSrc : x ∈ c.source := mem_chart_source _ _
  have hCont := c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source hSrc))
  have hAt : Filter.Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    change Filter.Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) at hCont
    rwa [c.left_inv hSrc] at hCont
  exact hAt.eventually h

theorem critical_iff_of_germ_add_const
    {f g : M → ℝ} {x : M} {a : ℝ} (h : g =ᶠ[𝓝 x] fun y => f y + a)
    (hf : ContMDiff (J n) R ∞ f) (hg : ContMDiff (J n) R ∞ g) :
    mfderiv (J n) R g x = 0 ↔ mfderiv (J n) R f x = 0 := by
  have hx : x ∈ (chartAt (V n) x).source := mem_chart_source _ _
  have he := (preferredChart_germ_add_const (n := n) h).fderiv_eq (𝕜 := ℝ)
  exact (fderiv_chart_eq_zero_iff_mfderiv_eq_zero hg hx).symm.trans
    ((by rw [he, fderiv_add_const] :
      fderiv ℝ (g ∘ (chartAt (V n) x).symm) (chartAt (V n) x x) = 0 ↔
        fderiv ℝ (f ∘ (chartAt (V n) x).symm) (chartAt (V n) x x) = 0).trans
      (fderiv_chart_eq_zero_iff_mfderiv_eq_zero hf hx))

private theorem centeredHessian_eq_of_germ_add_const
    {f g : M → ℝ} {x : M} {a : ℝ} (h : g =ᶠ[𝓝 x] fun y => f y + a) :
    morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) g x) 0 =
      morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) f x) 0 := by
  let c := chartAt (V n) x
  rw [centeredMorseCoordinateFunction_hessian, centeredMorseCoordinateFunction_hessian]
  refine (morseHessianMatrix_congr_of_eventuallyEq (preferredChart_germ_add_const (n := n) h)).trans ?_
  unfold morseHessianMatrix
  have he : fderiv ℝ (fun y => (f ∘ c.symm) y + a) = fderiv ℝ (f ∘ c.symm) := by
    funext y
    exact fderiv_add_const a
  rw [he]

set_option maxHeartbeats 5200000 in
/-- A finite critical set in a compact subset can be given distinct
critical values by perturbing in an open region containing the
critical points. Within the compact set, the critical points and
their Hessians are preserved. -/
theorem exists_distinct_critical_values_on_compact_subset
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff (J n) R ∞ f) {K G : Set M}
    (hK : IsCompact K) (hG : IsOpen G)
    (hFin : {x ∈ K | mfderiv (J n) R f x = 0}.Finite)
    (hIn : {x ∈ K | mfderiv (J n) R f x = 0} ⊆ G) :
    ∃ g : M → ℝ, ContMDiff (J n) R ∞ g ∧ EqOn g f Gᶜ ∧
      {x ∈ K | mfderiv (J n) R g x = 0} = {x ∈ K | mfderiv (J n) R f x = 0} ∧
      InjOn g {x ∈ K | mfderiv (J n) R g x = 0} ∧
      ∀ x ∈ K, mfderiv (J n) R g x = 0 →
        morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) g x) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin n) f x) 0 := by
  classical
  let T := {x ∈ K | mfderiv (J n) R f x = 0}
  let ι := (↑T : Type)
  letI : Fintype ι := hFin.fintype
  obtain ⟨U, hU, hUdisj⟩ := exists_disjoint_open_neighborhoods_of_finite_closed_family
    (fun i : ι => ({i.val} : Set M)) (fun _ => isClosed_singleton)
    (fun i j hij => disjoint_singleton.mpr (fun h => hij (Subtype.ext h)))
  let O (i : ι) := U i ∩ G
  have ho (i : ι) : IsOpen (O i) := (hU i).1.inter hG
  have hPoint (i : ι) : i.val ∈ O i := ⟨(hU i).2 (mem_singleton _), hIn i.property⟩
  have hBump (i : ι) : ∃ (b : C^∞⟮J n, M; R, ℝ⟯) (W : Set M),
      IsOpen W ∧ i.val ∈ W ∧ W ⊆ O i ∧ EqOn b 1 W ∧ EqOn b 0 (O i)ᶜ := by
    obtain ⟨b, hZero, hOne, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (J n)
      (ho i).isClosed_compl isClosed_singleton
      (Set.disjoint_left.mpr (fun x hx hx' => hx (show x ∈ O i from hx' ▸ hPoint i))) (n := ⊤)
    obtain ⟨W, hW, hiW, hEq⟩ := mem_nhdsSet_iff_exists.mp (show {x | b x = 1} ∈ 𝓝ˢ ({i.val} : Set M) from hOne)
    refine ⟨b, W ∩ O i, hW.inter (ho i), ⟨hiW (mem_singleton _), hPoint i⟩,
      inter_subset_right, fun _ hx => hEq hx.1, fun _ hx => hZero.self_of_nhdsSet _ hx⟩
  choose b W hW hiW hWO hOne hZero using hBump
  let F (a : ι → ℝ) (x : M) := f x + ∑ i, a i * b i x
  have hF : ContMDiff (𝓘(ℝ, ι → ℝ).prod (J n)) R ∞ (uncurry F) := by
    apply (hf.comp contMDiff_snd).add
    apply contMDiff_finsetSum
    intro i _
    let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (L.contDiff.contMDiff.comp contMDiff_fst).mul ((b i).contMDiff.comp contMDiff_snd)
  have hShift (a : ι → ℝ) (i : ι) (x : M) (hx : x ∈ W i) : F a x = f x + a i := by
    have hVan (j : ι) (hji : j ≠ i) : b j x = 0 :=
      hZero j (fun hj => Set.disjoint_left.mp (hUdisj hji) hj.1 (hWO i hx).1)
    have hOne' : b i x = 1 := hOne i hx
    change f x + ∑ j, a j * b j x = f x + a i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hVan j hj, mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), hOne', mul_one]
  have hF₀ : F 0 = f := by
    ext x
    simp [F]
  let K₀ := K \ ⋃ i, W i
  have hK₀ : IsCompact K₀ := hK.diff (isOpen_iUnion hW)
  have hReg₀ (x : M) (hx : x ∈ K₀) : mfderiv (J n) R (F 0) x ≠ 0 := by
    rw [hF₀]
    intro hc
    let i : ι := ⟨x, hx.1, hc⟩
    exact hx.2 (mem_iUnion.mpr ⟨i, hiW i⟩)
  have hSmall := eventually_mfderiv_ne_zero_on_compact_parameter_family hF hK₀ hReg₀
  obtain ⟨a, ha, hInjective⟩ := exists_small_shift_injective_values (fun i : ι => f i.val) hSmall
  let g := F a
  have hg : ContMDiff (J n) R ∞ g := hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGerm (i : ι) (x : M) (hx : x ∈ W i) : g =ᶠ[𝓝 x] fun y => f y + a i :=
    ((hW i).eventually_mem hx).mono fun y hy => hShift a i y hy
  have hCrit : {x ∈ K | mfderiv (J n) R g x = 0} = T := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      have hMem : x ∈ ⋃ i, W i := by
        by_contra hn
        exact ha x ⟨hx, hn⟩ hd
      obtain ⟨i, hi⟩ := mem_iUnion.mp hMem
      exact ⟨hx, (critical_iff_of_germ_add_const (hGerm i x hi) hf hg).mp hd⟩
    · rintro ⟨hx, hd⟩
      let i : ι := ⟨x, hx, hd⟩
      exact ⟨hx, (critical_iff_of_germ_add_const (hGerm i x (hiW i)) hf hg).mpr hd⟩
  refine ⟨g, hg, ?_, hCrit, ?_, ?_⟩
  · intro x hx
    change f x + ∑ i, a i * b i x = f x
    have hz (i : ι) : b i x = 0 := hZero i (fun h => hx h.2)
    simp [hz]
  · rw [hCrit]
    intro x hx y hy he
    let i : ι := ⟨x, hx⟩
    let j : ι := ⟨y, hy⟩
    have h : f i.val + a i = f j.val + a j :=
      (hShift a i x (hiW i)).symm.trans (he.trans (hShift a j y (hiW j)))
    exact congrArg Subtype.val (hInjective h)
  · intro x hx hd
    let i : ι := ⟨x, hCrit ▸ (show x ∈ {x ∈ K | mfderiv (J n) R g x = 0} from ⟨hx, hd⟩)⟩
    exact centeredHessian_eq_of_germ_add_const (hGerm i x (hiW i))

end

end Uniruledness.AbelianCover

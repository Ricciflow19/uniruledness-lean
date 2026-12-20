import Uniruledness.AbelianCover.CompactOrientedFramedCircleFamilySurgery
import Uniruledness.AbelianCover.FramedCircleFamilyDistinguishedSurgery
import Uniruledness.AbelianCover.FramedCircleFamilyQuotient
import Uniruledness.AbelianCover.FramedCircleTubeLiftThroughExterior
import Uniruledness.AbelianCover.ShrinkingFramedCircleFamilySurgery
import Uniruledness.AbelianCover.FramedCircleFamilyCoverGermCongruence
import Uniruledness.AbelianCover.FramedCircleFamilyCoverTransport

/-! Realize replacement of the distinguished attaching circle by
an actual transported framing, preserving the final surgery manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M W Y ι : Type} [Finite ι] [DecidableEq ι] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [TopologicalSpace Y] {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) W] [IsManifold (J n) ∞ W] [ChartedSpace (Euc (n + 2)) Y]

/-- Reassemble the distinguished surgery when the retained family is
given under an equivalent indexing expression. -/
theorem exists_composed_distinguished_surgery_of_equal_retained_data
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    [Nonempty {j : ι // j ≠ i}]
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    [Nonempty (circleFamilySurgeryExterior a hρ)] [Nonempty (circleSurgeryCap n b)]
    (Ar : {j : ι // j ≠ i} → FramedInteriorCircleTube (J n) M (n + 1))
    (ρr : {j : ι // j ≠ i} → M → ℝ) (hρr : ∀ j, Continuous (ρr j))
    (hAr : Ar = fun j => A j.val) (heρr : ρr = fun j => ρ j.val)
    (C : FramedInteriorCircleTube (J n) M (n + 1)) (τ : M → ℝ)
    (hC : C = A i) (hτ : τ = ρ i) (hRad : b < C.radius)
    (R : FramedCircleFamilySurgeryCover Ar a b (circleFamilySurgeryExterior a hρr) W)
    (B : FramedInteriorCircleTube (J n) W (n + 1)) (σ : W → ℝ) (hσ : Continuous σ)
    (hLeft : ∀ x, σ (R.exterior x) = τ x.val)
    (hRight : ∀ j y, σ (R.cap j y) = b)
    (hRadius : ∀ p v, ‖v‖ ≤ b → σ (B.tube (p, v)) = ‖v‖)
    (hCoords : ∀ z ∈ C.tube.source, ∃ x : circleFamilySurgeryExterior a hρr,
      x.val = C.tube z ∧ B.tube z = R.exterior x)
    (T : FramedCircleFamilySurgeryCover (fun _ : Unit => B) a b
      (circleFamilySurgeryExterior a (fun _ : Unit => hσ)) Y) :
    Nonempty (FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y) := by
  subst Ar
  subst ρr
  subst C
  subst τ
  exact (framedCircleFamilySurgeryCover_iff_distinguished_surgery A i ha hab hRad ρ hρ
    R B σ hσ hLeft hRight hRadius hCoords).mpr ⟨T⟩

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 700000 in
/-- When the retained attaching circles normally generate, any
disjoint candidate circle can replace the distinguished circle
by a lifted aligned framing. All retained frames remain fixed, the
cutoffs shrink jointly, and the final marked surgery manifold is
the same. -/
theorem exists_replaced_distinguished_framedCircle_surgery
    (hn : 3 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (hWOrient : PositiveJacobianAtlas (J n) W)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    [Nonempty {j : ι // j ≠ i}]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (hDisj : Pairwise (fun j l => Disjoint (A j).tube.target (A l).tube.target))
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    (hRadius : ∀ j p v, ‖v‖ ≤ b → ρ j ((A j).tube (p, v)) = ‖v‖)
    (hBelow : ∀ j s, s ≤ b → ρ j ⁻¹' Iio s = (A j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s))
    (hOff : ∀ j, EqOn (ρ j) (fun _ => b) (A j).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (R : FramedCircleFamilySurgeryCover (fun j : {j : ι // j ≠ i} => A j.val) a b
      (circleFamilySurgeryExterior a (fun j : {j : ι // j ≠ i} => hρ j.val)) W)
    (C : FramedInteriorCircleTube (J n) M (n + 1))
    (hAvoid : ∀ j, Disjoint (A j).tube.target C.tube.target)
    (hNormal : ∀ (x : M) (s : ∀ j : {j : ι // j ≠ i}, Path x ((A j.val).core 1)),
      Subgroup.normalClosure (range (fun j => transportedLoop (s j)
        (fundamentalCircleLoop.map (A j.val).core.continuous))) = ⊤) :
    ∃ (B : FramedInteriorCircleTube (J n) M (n + 1)) (κ : ℝ),
      B.core = C.core ∧ B.tube.target ⊆ C.tube.target ∧ 0 < κ ∧ κ ≤ 1 ∧
      let A' (j : ι) := if j = i then B else A j
      (∀ j, κ * b < (A' j).radius) ∧
      Pairwise (fun j l => Disjoint (A' j).tube.target (A' l).tube.target) ∧
      ∃ (τ : ι → M → ℝ) (hτ : ∀ j, Continuous (τ j)),
        (∀ j p v, ‖v‖ ≤ κ * b → τ j ((A' j).tube (p, v)) = ‖v‖) ∧
        (∀ j s, s ≤ κ * b → τ j ⁻¹' Iio s = (A' j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s)) ∧
        (∀ j, EqOn (τ j) (fun _ => κ * b) (A' j).tube.targetᶜ) ∧
        Nonempty (FramedCircleFamilySurgeryCover A' (κ * a) (κ * b)
          (circleFamilySurgeryExterior (κ * a) hτ) Y) := by
  classical
  let I := {j : ι // j ≠ i}
  let V := circleFamilySurgeryExterior a (fun j : I => hρ j.val)
  let Ar (j : I) := A j.val
  have hArDisj : Pairwise (fun j l => Disjoint (Ar j).tube.target (Ar l).tube.target) :=
    fun j l hj => hDisj (fun he => hj (Subtype.ext he))
  have hb := ha.trans hab
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨hPath, _⟩ := framedCircleFamilyExterior_fundamentalGroup_bijective hn₂ q₀ Ar hArDisj
    ha hab (fun j => hRad j.val) (fun j => ρ j.val) (fun j => hρ j.val)
    (fun j => hRadius j.val) (fun j => hBelow j.val b le_rfl) (fun j => hOff j.val)
  let : PathConnectedSpace V := hPath
  let x : V := Classical.choice inferInstance
  have hFullPath := (framedCircleFamilyExterior_fundamentalGroup_bijective hn₂ q₀ A hDisj ha hab
    hRad ρ hρ hRadius (fun j => hBelow j b le_rfl) hOff).1
  let : PathConnectedSpace (circleFamilySurgeryExterior a hρ) := hFullPath
  let : Nonempty (circleSurgeryCap n b) := ⟨⟨(0, q₀), by simpa using hb⟩⟩
  obtain ⟨P, σ, hPR, hσ, hLeft, hRight, hCoord, hRP, hBP, hOP, hTargetP, hCoreP⟩ :=
    R.exists_transferred_extra_tube_with_cutoff ha hab (fun j => hRad j.val) (fun j => hOff j.val)
      (A i) (fun j => hDisj j.property) (hRad i) (ρ i) (hρ i) (hRadius i) (hBelow i) (hOff i)
  obtain ⟨T⟩ := (framedCircleFamilySurgeryCover_iff_distinguished_surgery A i ha hab (hRad i)
    ρ hρ R P σ hσ hLeft hRight hRP hCoord).mp ⟨S⟩
  have hKeep (D : FramedInteriorCircleTube (J n) M (n + 1))
      (hD : ∀ j : I, Disjoint (Ar j).tube.target D.tube.target) : D.tube.target ⊆ V := by
    intro y hy j
    change a < ρ j.val y
    rw [hOff j.val (fun hz => disjoint_left.mp (hD j) hz hy)]
    exact hab
  have hCoreIn (D : FramedInteriorCircleTube (J n) M (n + 1)) (p : Circle) : D.core p ∈ D.tube.target := by
    rw [← D.tube_core]
    exact D.tube.map_source (D.tube_source.symm ▸ ⟨mem_univ _, mem_ball_self D.radius_pos⟩)
  have hKeepC := hKeep C (fun j => hAvoid j.val)
  have hEmb : IsOpenEmbedding R.exterior := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨R.exterior_local.contMDiff.continuous, R.exterior_injective, R.exterior_local.isOpenMap⟩
  obtain ⟨Q, hTargetQ, hCoreQ, _, _⟩ := exists_transferred_framed_interior_circle_tube_with_coordinates
    C V hKeepC R.exterior R.exterior_local hEmb
  let f : C(Circle, V) :=
    ⟨fun p => ⟨(A i).core p, hKeep (A i) (fun j => hDisj j.property) (hCoreIn (A i) p)⟩,
      (A i).core.continuous.subtype_mk _⟩
  let g : C(Circle, V) :=
    ⟨fun p => ⟨C.core p, hKeepC (hCoreIn C p)⟩, C.core.continuous.subtype_mk _⟩
  let j : C(V, W) := ⟨R.exterior, R.exterior_local.contMDiff.continuous⟩
  have hP : P.core = j.comp f := ContinuousMap.ext fun p => by
    obtain ⟨z, hz, he⟩ := hCoreP p
    exact he.trans (congrArg R.exterior (Subtype.ext hz))
  have hQ : Q.core = j.comp g := ContinuousMap.ext fun p => by
    obtain ⟨z, hz, he⟩ := hCoreQ p
    exact he.trans (congrArg R.exterior (Subtype.ext hz))
  let p := PathConnectedSpace.somePath x (f 1)
  let q := PathConnectedSpace.somePath x (g 1)
  let r (l : I) := PathConnectedSpace.somePath x.val ((Ar l).core 1)
  have hHom : P.core.Homotopic Q.core := by
    rw [hP, hQ]
    apply R.circle_homotopic_after_normal_relation hn₂ q₀ ha hab (fun l => hRad l.val) hArDisj
      (fun l => hRadius l.val) (fun l => hBelow l.val b le_rfl) (fun l => hOff l.val) x r f g p q
    rw [hNormal x.val r]
    exact Subgroup.mem_top _
  have hPQ : Disjoint P.tube.target Q.tube.target := by
    rw [hTargetP, hTargetQ]
    apply disjoint_left.mpr
    rintro y ⟨u, hu, rfl⟩ ⟨w, hw, he⟩
    exact disjoint_left.mp (hAvoid i) hu (R.exterior_injective he ▸ hw)
  let obs : Euc 0 → W := fun _ => P.core 1
  obtain ⟨_, _, _, H, F, _, hFC, hFR, hAlign⟩ :=
    exists_aligned_framing_of_homotopic_framed_cores_fixing_neighborhood
      (by omega : 4 < n + 1 + 1) hWOrient P Q hPQ q₀.val q₀.val
      (mem_sphere_zero_iff_norm.mp q₀.property) (mem_sphere_zero_iff_norm.mp q₀.property) hHom
      (show ContMDiff 𝓘(ℝ, Euc 0) (J n) ∞ obs from contMDiff_const)
      (by rw [finrank_euclideanSpace_fin]; omega) (Q := ∅) isClosed_empty
      (empty_subset _) (fun _ => notMem_empty _) (fun _ => notMem_empty _)
  let G : Opens M := ⟨C.tube.target, C.tube.open_target⟩
  let inc (z : G) : V := ⟨z.val, hKeepC z.property⟩
  let l : G → W := R.exterior ∘ inc
  have hInc : IsLocalDiffeomorph (J n) (J n) ∞ inc :=
    isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := J n) G) V
      (fun z => (inc z).property)
  have hl : IsLocalDiffeomorph (J n) (J n) ∞ l :=
    fun z => (hInc z).comp _ _ (R.exterior_local (inc z))
  have hLEmb : IsOpenEmbedding l := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨hl.contMDiff.continuous, R.exterior_injective.comp (fun _ _ he => Subtype.ext (congrArg (Subtype.val : V → M) he)), hl.isOpenMap⟩
  let gG : C(Circle, G) := ⟨fun p => ⟨C.core p, hCoreIn C p⟩, C.core.continuous.subtype_mk _⟩
  have hFCore (p : Circle) : F.core p = l (gG p) := by
    rw [hFC, hQ]
    rfl
  obtain ⟨F', B, hFCore', _, hGerm, hBR, hBTarget, hBCore, hLift⟩ :=
    exists_framedCircleTube_lift_through_open_exterior G l hl hLEmb F gG hFCore
  let κ := min 1 (B.radius / (2 * b))
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos B.radius_pos (mul_pos zero_lt_two hb))
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκb : κ * b < B.radius := by
    calc
      κ * b ≤ (B.radius / (2 * b)) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
      _ = B.radius / 2 := by field_simp
      _ < B.radius := half_lt_self B.radius_pos
  have hNewA : ∀ l : I, κ * b < (Ar l).radius :=
    fun l => (mul_le_of_le_one_left hb.le hκ₁).trans_lt (hRad l.val)
  let σF := σ ∘ H.symm
  have hσF : Continuous σF := hσ.comp H.symm.continuous
  have hForward (z : Circle × Euc (n + 1)) : H.symm (F.tube z) = P.tube z := by
    rw [← hAlign z.1 z.2, H.symm_apply_apply]
  have hRF (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b) : σF (F.tube (p, v)) = ‖v‖ := by
    change σ (H.symm (F.tube (p, v))) = _
    rw [hForward]
    exact hRP p v hv
  have hBF : σF ⁻¹' Iio b = F.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := (hBP b le_rfl) ▸ (show H.symm y ∈ σ ⁻¹' Iio b from hy)
      exact ⟨z, hz, H.symm.injective ((hForward z).trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      change σ (H.symm (F.tube z)) < b
      rw [hForward]
      exact show P.tube z ∈ σ ⁻¹' Iio b from (hBP b le_rfl).symm ▸ mem_image_of_mem P.tube hz
  obtain ⟨TF, _, _⟩ := exists_mapped_framed_circle_family_surgery_cover
    (fun _ : Unit => P) (fun _ : Unit => F) H.symm (Diffeomorph.refl (J n) Y ∞)
    (fun _ => hForward) (circleFamilySurgeryExterior a (fun _ : Unit => hσ))
    (circleFamilySurgeryExterior a (fun _ : Unit => hσF)) (fun _ => Iff.rfl) T
  obtain ⟨σs, hσs, hRs, hBs, _, TS, _, _, _, _⟩ :=
    exists_shrunk_framedCircleFamilySurgeryCover (fun _ : Unit => F) (fun _ : Unit => F') ha hab hκ hκ₁
      (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => (hFR.trans hPR).symm ▸ hRad i)
      (fun _ => hBR ▸ hκb) (fun _ p v _ => congrFun hGerm (p, v))
      (fun _ => σF) (fun _ => hσF) (fun _ => hRF) (fun _ => hBF) TF
  obtain ⟨ρs, hρs, hRr, hBr, hOr, RR, D, hD, hExt, _⟩ :=
    exists_shrunk_framedCircleFamilySurgeryCover Ar Ar ha hab hκ hκ₁ hArDisj (fun l => hRad l.val)
      hNewA (fun _ _ _ _ => rfl) (fun l => ρ l.val) (fun l => hρ l.val)
      (fun l => hRadius l.val) (fun l => hBelow l.val b le_rfl) R
  let V' := circleFamilySurgeryExterior (κ * a) hρs
  obtain ⟨τB, hτB, hRB, hBB, hOB⟩ :=
    exists_framedTube_radial_cutoff_constant_outside B.tube B.tube_source hκb
  have hAvoidB (l : I) : Disjoint (Ar l).tube.target B.tube.target :=
    (hAvoid l.val).mono_right hBTarget
  obtain ⟨B', τ', hBR', hτ', hL', hR', hCoords', hRB', hBB', hOB', _, _⟩ :=
    RR.exists_transferred_extra_tube_with_cutoff (mul_pos hκ ha) (mul_lt_mul_of_pos_left hab hκ)
      hNewA hOr B hAvoidB hκb τB hτB hRB hBB hOB
  have hSame (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ κ * b) :
      B'.tube (p, v) = F'.tube (p, v) := by
    have hs : (p, v) ∈ B.tube.source :=
      B.tube_source.symm ▸ ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt hκb)⟩
    obtain ⟨u, hu, hLift'⟩ := hLift (p, v) hs
    obtain ⟨u', hu', hB'⟩ := hCoords' (p, v) hs
    have hFix : D u.val = u.val := hD (fun hh => by
      obtain ⟨l, h⟩ := mem_iUnion.mp hh
      exact disjoint_left.mp (hAvoid l.val) h u.property)
    have hExt' : RR.exterior u' = R.exterior (inc u) :=
      hExt (inc u) u' (show u'.val = D u.val from hu'.trans (hu.symm.trans hFix.symm))
    exact hB'.trans (hExt'.trans hLift')
  obtain ⟨T', _⟩ := TS.exists_of_same_framed_disks (mul_pos hκ ha) (mul_lt_mul_of_pos_left hab hκ)
    (B := fun _ : Unit => B') (hσ := fun _ => hτ') (fun _ => hSame) hRs (fun _ => hRB')
    (fun u => hBs u _ le_rfl) (fun _ => hBB' _ le_rfl)
  let A' (l : ι) := if l = i then B else A l
  let τ (l : ι) := if h : l = i then τB else ρs ⟨l, h⟩
  have hA' (l : I) : A' l.val = Ar l := ite_eq_right l.property
  have hτr (l : I) : τ l.val = ρs l := dite_eq_right l.property
  have hAi : A' i = B := ite_eq_left rfl
  have hτi : τ i = τB := dite_eq_left rfl
  have hRadAll (l : ι) : κ * b < (A' l).radius := by
    by_cases he : l = i
    · subst l
      rw [hAi]; exact hκb
    · rw [hA' ⟨l, he⟩]; exact hNewA ⟨l, he⟩
  have hDisjAll : Pairwise (fun l k => Disjoint (A' l).tube.target (A' k).tube.target) := by
    intro l k hlk
    by_cases hl : l = i
    · subst l
      rw [hAi, hA' ⟨k, Ne.symm hlk⟩]
      exact (hAvoidB ⟨k, Ne.symm hlk⟩).symm
    · by_cases hk : k = i
      · subst k
        rw [hAi, hA' ⟨l, hl⟩]
        exact hAvoidB ⟨l, hl⟩
      · rw [hA' ⟨l, hl⟩, hA' ⟨k, hk⟩]
        exact hDisj hlk
  have hτ (l : ι) : Continuous (τ l) := by
    by_cases he : l = i
    · subst l; rw [hτi]; exact hτB
    · rw [hτr ⟨l, he⟩]; exact hρs ⟨l, he⟩
  have hRadiusAll (l : ι) (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ κ * b) :
      τ l ((A' l).tube (p, v)) = ‖v‖ := by
    by_cases he : l = i
    · subst l; rw [hAi, hτi]; exact hRB p v hv
    · rw [hA' ⟨l, he⟩, hτr ⟨l, he⟩]; exact hRr ⟨l, he⟩ p v hv
  have hBelowAll (l : ι) (s : ℝ) (hs : s ≤ κ * b) :
      τ l ⁻¹' Iio s = (A' l).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) := by
    by_cases he : l = i
    · subst l; rw [hAi, hτi]; exact hBB s hs
    · rw [hA' ⟨l, he⟩, hτr ⟨l, he⟩]; exact hBr ⟨l, he⟩ s hs
  have hOffAll (l : ι) : EqOn (τ l) (fun _ => κ * b) (A' l).tube.targetᶜ := by
    by_cases he : l = i
    · subst l; rw [hAi, hτi]; exact hOB
    · rw [hA' ⟨l, he⟩, hτr ⟨l, he⟩]; exact hOr ⟨l, he⟩
  have hPath' := (framedCircleFamilyExterior_fundamentalGroup_bijective hn₂ q₀ A' hDisjAll
    (mul_pos hκ ha) (mul_lt_mul_of_pos_left hab hκ) hRadAll τ hτ hRadiusAll
    (fun l => hBelowAll l _ le_rfl) hOffAll).1
  let : PathConnectedSpace (circleFamilySurgeryExterior (κ * a) hτ) := hPath'
  let : Nonempty (circleSurgeryCap n (κ * b)) := ⟨⟨(0, q₀), by simpa using mul_pos hκ hb⟩⟩
  have hEqA : (fun l : I => A' l.val) = Ar := funext hA'
  have hEqτ : (fun l : I => τ l.val) = ρs := funext hτr
  have hFinal := exists_composed_distinguished_surgery_of_equal_retained_data A' i (mul_pos hκ ha) (mul_lt_mul_of_pos_left hab hκ)
    τ hτ Ar ρs hρs hEqA.symm hEqτ.symm B τB hAi.symm hτi.symm hκb RR B' τ' hτ'
    hL' hR' hRB' hCoords' T'
  exact ⟨B, κ, ContinuousMap.ext hBCore, hBTarget, hκ, hκ₁,
    hRadAll, hDisjAll, τ, hτ, hRadiusAll, hBelowAll, hOffAll, hFinal⟩

end

end Uniruledness.AbelianCover

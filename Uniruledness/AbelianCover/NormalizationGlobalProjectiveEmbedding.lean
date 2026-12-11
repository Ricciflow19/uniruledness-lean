import Uniruledness.AbelianCover.NormalizationGlobalProjectiveMap
import Uniruledness.AppendixA.ToricProjectiveEmbedding

/-!
# A global closed projective-product embedding of the normalized cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A graph in a relative product is a closed immersion if it has the
prescribed closed product models over an open cover of the first factor. -/
theorem pullbackLift_isClosedImmersion_of_localProducts
    {Z X P S : Scheme.{u}} (n : Z ⟶ X) (b : X ⟶ S) (p : P ⟶ S)
    (f : Z ⟶ P) (hf : n ≫ b = f ≫ p) (C : X.OpenCover)
    (hLocal : ∀ i : C.I₀,
      letI := C.map_prop i
      let V := n ⁻¹ᵁ (C.f i).opensRange
      ∃ j : V.toScheme ⟶ pullback (C.f i ≫ b) p,
        IsClosedImmersion j ∧ j ≫ pullback.fst _ _ ≫ C.f i = V.ι ≫ n ∧
        j ≫ pullback.snd _ _ = V.ι ≫ f) :
    IsClosedImmersion (pullback.lift n f hf) := by
  let l := pullback.lift n f hf
  let y := pullback.fst b p
  let E := Scheme.Pullback.openCoverOfLeft C b p
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) E).mpr
  intro i
  letI : IsOpenImmersion (C.f i) := C.map_prop i
  let U := (C.f i).opensRange
  let V := n ⁻¹ᵁ U
  let m := pullback.map (C.f i ≫ b) p b p (C.f i) (𝟙 _) (𝟙 _) (by simp) (by simp)
  obtain ⟨j, hJ, hF, hS⟩ := hLocal i
  have hY : IsPullback (pullback.fst (C.f i ≫ b) p) m (C.f i) y := by
    simpa [← IsPullback.paste_vert_iff (IsPullback.of_hasPullback b p), m, y] using
      (IsPullback.of_hasPullback (C.f i ≫ b) p)
  have hM₁ : m ≫ y = pullback.fst (C.f i ≫ b) p ≫ C.f i := by simp [m, y]
  have hM₂ : m ≫ pullback.snd b p = pullback.snd (C.f i ≫ b) p := by simp [m]
  have hComm : V.ι ≫ l = j ≫ m := by
    apply pullback.hom_ext
    · simp only [Category.assoc, l, pullback.lift_fst, hM₁, hF, y] <;> rfl
    · simp only [Category.assoc, l, pullback.lift_snd, hM₂, hS] <;> rfl
  have hOuter : IsPullback (j ≫ pullback.fst (C.f i ≫ b) p) V.ι (C.f i) n :=
    IsOpenImmersion.isPullback _ _ _ _ hF.symm (Scheme.Opens.opensRange_ι V).symm
  have hL : l ≫ y = n := pullback.lift_fst _ _ _
  have hP : IsPullback V.ι j l m :=
    (IsPullback.paste_vert_iff hY.flip hComm).mp (by rw [hL]; exact hOuter.flip)
  have hEq : pullback.snd l m = hP.isoPullback.inv ≫ j := by
    calc
      _ = hP.isoPullback.inv ≫ hP.isoPullback.hom ≫ pullback.snd l m :=
        (hP.isoPullback.inv_hom_id_assoc _).symm
      _ = _ := congrArg (fun t => hP.isoPullback.inv ≫ t) hP.isoPullback_hom_snd
  letI : IsClosedImmersion j := hJ
  change IsClosedImmersion (pullback.snd l m)
  rw [hEq]
  infer_instance

variable (K : Type u) [Field K] [CharZero K]

local instance globalEmbeddingBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev X := toricScheme K
private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)
private abbrev b := toricStructureMap K
private abbrev p := branchProjectiveStructureMap K
private abbrev L := KummerField (hBranchRatio K)
private abbrev d := extensionToNormalization (X K) (L K)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized threefold is a closed subscheme of the product
of the toric base and absolute projective three-space. -/
theorem hBranchNormalization_has_globalProjectiveProductEmbedding_withGenericPoint
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Z K ⟶ pullback (b K) (p K),
      IsClosedImmersion j ∧ j ≫ pullback.fst (b K) (p K) = n K ∧
      d K ≫ j ≫ pullback.snd (b K) (p K) = hBranchNormalization_genericProjectivePoint K hζ := by
  obtain ⟨f, hf, hGeneric, h⟩ := hBranchNormalization_has_globalProjectiveMap_withGenericPoint K hζ
  choose i C hC using h
  let O : (X K).OpenCover := {
    I₀ := X K
    X x := Spec (C x).ring
    f x := (C x).chart
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun x => (C x).chartOpenImmersion⟩
      letI := (C x).chartOpenImmersion
      obtain ⟨y, _, hy⟩ := (hC x).1
      exact ⟨x, y, hy⟩ }
  let l := pullback.lift (n K) f hf.symm
  refine ⟨l, pullbackLift_isClosedImmersion_of_localProducts (n K) (b K) (p K) f hf.symm O ?_,
    pullback.lift_fst _ _ _, ?_⟩
  swap
  · rw [show l ≫ pullback.snd (b K) (p K) = f from pullback.lift_snd _ _ _]
    exact hGeneric
  intro x
  letI := (C x).chartOpenImmersion
  letI := (C x).ground
  let c := (C x).chart
  let k := Spec.map (CommRingCat.ofHom (algebraMap K (C x).ring))
  obtain ⟨_, j, hJ, hF, hS⟩ := hC x
  have hU : c ''ᵁ ⊤ = c.opensRange := c.image_top_eq_opensRange
  change ∃ j' : ((n K) ⁻¹ᵁ c.opensRange).toScheme ⟶ pullback (c ≫ b K) (p K), _
  rw [← hU]
  have hk : c ≫ b K = k := (C x).overGround
  let E := pullback.congrHom hk.symm (rfl : p K = p K)
  have hE {a a' : Spec (C x).ring ⟶ Spec (CommRingCat.of K)} (ha : a = a') :
      (pullback.congrHom ha (rfl : p K = p K)).hom ≫ pullback.fst a' (p K) = pullback.fst a (p K) ∧
      (pullback.congrHom ha (rfl : p K = p K)).hom ≫ pullback.snd a' (p K) = pullback.snd a (p K) := by
    subst a'
    simp [pullback.congrHom]
  letI : IsClosedImmersion j := hJ
  refine ⟨j ≫ E.hom, inferInstance, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← Category.assoc E.hom, (hE hk.symm).1]
    exact hF
  · change (j ≫ E.hom) ≫ pullback.snd (c ≫ b K) (p K) = _
    rw [Category.assoc, (hE hk.symm).2]
    exact hS

theorem hBranchNormalization_has_globalProjectiveProductEmbedding
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Z K ⟶ pullback (b K) (p K),
      IsClosedImmersion j ∧ j ≫ pullback.fst (b K) (p K) = n K := by
  obtain ⟨j, hJ, hF, _⟩ := hBranchNormalization_has_globalProjectiveProductEmbedding_withGenericPoint K hζ
  exact ⟨j, hJ, hF⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The toric projective embedding gives a closed embedding of the
normalization into a product of two absolute projective spaces. -/
theorem hBranchNormalization_has_absoluteProjectiveProductEmbedding_withGenericPoint
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Z K ⟶ pullback (toricAmbientProjectiveStructureMap K) (p K),
      IsClosedImmersion j ∧ j ≫ pullback.fst _ _ =
        n K ≫ toricProjectiveEmbedding K ∧
        d K ≫ j ≫ pullback.snd _ _ = hBranchNormalization_genericProjectivePoint K hζ := by
  obtain ⟨j, hJ, hj, hGeneric⟩ :=
    hBranchNormalization_has_globalProjectiveProductEmbedding_withGenericPoint K hζ
  let a := toricAmbientProjectiveStructureMap K
  let i := toricProjectiveEmbedding K
  have hi : i ≫ a = b K := toricProjectiveEmbedding_comp_structureMap K
  let e := pullback.congrHom hi.symm (rfl : p K = p K)
  let E := pullbackRightPullbackFstIso a (p K) i
  let q := E.inv ≫ pullback.snd i (pullback.fst a (p K))
  letI : IsClosedImmersion i := toricProjectiveEmbedding_isClosedImmersion K
  letI : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (E.inv ≫ pullback.snd i _))
  letI : IsClosedImmersion j := hJ
  refine ⟨j ≫ e.hom ≫ q, inferInstance, ?_, ?_⟩
  swap
  · have hQ : q ≫ pullback.snd a (p K) = pullback.snd (i ≫ a) (p K) :=
      pullbackRightPullbackFstIso_inv_snd_snd a (p K) i
    have hE {a' a'' : X K ⟶ Spec (CommRingCat.of K)} (ha : a' = a'') :
        (pullback.congrHom ha (rfl : p K = p K)).hom ≫ pullback.snd a'' (p K) =
          pullback.snd a' (p K) := by
      subst a''
      simp [pullback.congrHom]
    simp only [Category.assoc]
    change d K ≫ j ≫ e.hom ≫ q ≫ pullback.snd a (p K) = _
    rw [hQ, show e.hom ≫ pullback.snd (i ≫ a) (p K) = pullback.snd (b K) (p K)
      from hE hi.symm]
    exact hGeneric
  have hQ : q ≫ pullback.fst a (p K) = pullback.fst (i ≫ a) (p K) ≫ i := by
    exact pullbackRightPullbackFstIso_inv_snd_fst a (p K) i
  have hE {a' a'' : X K ⟶ Spec (CommRingCat.of K)} (ha : a' = a'') :
      (pullback.congrHom ha (rfl : p K = p K)).hom ≫ pullback.fst a'' (p K) = pullback.fst a' (p K) := by
    subst a''
    simp [pullback.congrHom]
  calc
    _ = j ≫ e.hom ≫ q ≫ pullback.fst a (p K) := by simp only [Category.assoc] <;> rfl
    _ = j ≫ e.hom ≫ pullback.fst (i ≫ a) (p K) ≫ i := congrArg (fun v => j ≫ e.hom ≫ v) hQ
    _ = _ := by rw [← Category.assoc e.hom, hE hi.symm, ← Category.assoc j, hj]

theorem hBranchNormalization_has_absoluteProjectiveProductEmbedding
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Z K ⟶ pullback (toricAmbientProjectiveStructureMap K) (p K),
      IsClosedImmersion j ∧ j ≫ pullback.fst _ _ = n K ≫ toricProjectiveEmbedding K := by
  obtain ⟨j, hJ, hF, _⟩ := hBranchNormalization_has_absoluteProjectiveProductEmbedding_withGenericPoint K hζ
  exact ⟨j, hJ, hF⟩

end

end Uniruledness.AbelianCover

-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S0.Certificates.Algebra.ReesPartialInnerFiniteness
import D5.S0.Certificates.Algebra.ReesBrandtInversePresentation

open D5.S0.Certificates.Algebra.ReesPartialInner

private noncomputable def reesEquiv {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    (P : Λ → I → G) : WishReesElt I Λ G ≃ Rees P where
  toFun x := ⟨(x.row, x.col), x.entry⟩
  invFun x := ⟨x.block.1, x.block.2, x.entry⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private theorem relation_ext {X : Type*} {f g : WishReesRelation X}
    (h : ∀ x y, f.graph x y ↔ g.graph x y) : f = g := by
  have hg : f.graph = g.graph := funext fun x => funext fun y => propext (h x y)
  cases f
  cases g
  cases hg
  rfl

private noncomputable def graphHom {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    (P : Λ → I → G) :
    PartialMaps (Rees P) →* WishReesRelation (WishReesElt I Λ G) where
  toFun f := ⟨fun x y => f.map (reesEquiv P x) = some (reesEquiv P y)⟩
  map_one' := by
    apply relation_ext
    intro x y
    change some (reesEquiv P x) = some (reesEquiv P y) ↔ x = y
    exact ⟨fun h => (reesEquiv P).injective (Option.some.inj h), fun h => by rw [h]⟩
  map_mul' f g := by
    apply relation_ext
    intro x z
    change (f.map.trans g.map) (reesEquiv P x) = some (reesEquiv P z) ↔
      ∃ y, f.map (reesEquiv P x) = some (reesEquiv P y) ∧
        g.map (reesEquiv P y) = some (reesEquiv P z)
    rw [PEquiv.trans_eq_some]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨y, rfl⟩ := (reesEquiv P).surjective y
      exact ⟨y, hy, hz⟩
    · rintro ⟨y, hy, hz⟩
      exact ⟨reesEquiv P y, hy, hz⟩

private theorem graphHom_injective {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    (P : Λ → I → G) : Function.Injective (graphHom P) := by
  intro f g h
  have hmap : f.map = g.map := by
    apply PEquiv.ext
    intro x
    obtain ⟨x, rfl⟩ := (reesEquiv P).surjective x
    apply Option.ext
    intro y
    obtain ⟨y, rfl⟩ := (reesEquiv P).surjective y
    exact Iff.of_eq (congrArg (fun r : WishReesRelation (WishReesElt I Λ G) => r.graph x y) h)
  cases f
  cases g
  cases hmap
  rfl

private theorem graph_reverse {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G} (f : PartialMaps (Rees P)) :
    graphHom P ⟨f.map.symm⟩ = wishReesReverse (graphHom P f) := by
  apply relation_ext
  intro x y
  exact PEquiv.eq_some_iff f.map

private noncomputable def reesLeft {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G} (u : WithOne (Rees P)) (x : Rees P) : Rees P :=
  WithOne.recOneCoe x (· * x) u

private noncomputable def reesRight {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G} (x : Rees P) (u : WithOne (Rees P)) : Rees P :=
  WithOne.recOneCoe x (x * ·) u

private theorem coe_reesLeft {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G} (u : WithOne (Rees P)) (x : Rees P) :
    (↑(reesLeft u x) : WithOne (Rees P)) = u * ↑x := by
  cases u <;> rfl

private theorem coe_reesRight {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G} (x : Rees P) (u : WithOne (Rees P)) :
    (↑(reesRight x u) : WithOne (Rees P)) = ↑x * u := by
  cases u <;> rfl

private noncomputable def SameAction {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    (P : Λ → I → G) (a : WithOne (Rees P))
    (u : Option (WishReesElt I Λ G)) : Prop :=
  (∀ x, reesLeft a (reesEquiv P x) = reesEquiv P (wishReesLeft P u x)) ∧
  (∀ x, reesRight (reesEquiv P x) a = reesEquiv P (wishReesRight P x u))

private theorem generator_graph {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G}
    {a b : WithOne (Rees P)} {u v : Option (WishReesElt I Λ G)}
    (ha : SameAction P a u) (hb : SameAction P b v) :
    graphHom P (generator a b) = wishReesGenerator P u v := by
  classical
  obtain ⟨haLeft, haRight⟩ := ha
  obtain ⟨hbLeft, hbRight⟩ := hb
  apply relation_ext
  intro x y
  have hl : (↑(reesLeft a (reesLeft b (reesEquiv P x))) : WithOne (Rees P)) =
      a * b * ↑(reesEquiv P x) := by
    rw [coe_reesLeft, coe_reesLeft, mul_assoc]
  have hr : (↑(reesRight (reesRight (reesEquiv P x) a) b) : WithOne (Rees P)) =
      ↑(reesEquiv P x) * (a * b) := by
    rw [coe_reesRight, coe_reesRight, mul_assoc]
  have hd : Domain a b (reesEquiv P x) ↔
      wishReesLeft P u (wishReesLeft P v x) = x ∧
      wishReesRight P (wishReesRight P x u) v = x := by
    unfold Domain
    rw [← hl, ← hr, hbLeft, haLeft, haRight, hbRight]
    simp only [WithOne.coe_inj, Equiv.apply_eq_iff_eq]
  change ((if Domain a b (reesEquiv P x) then
      some (reesRight (reesLeft b (reesEquiv P x)) a) else none) = some (reesEquiv P y)) ↔
    wishReesLeft P u (wishReesLeft P v x) = x ∧
      wishReesRight P (wishReesRight P x u) v = x ∧
      wishReesRight P (wishReesLeft P v x) u = y
  rw [hbLeft, haRight]
  by_cases h : Domain a b (reesEquiv P x)
  · rw [if_pos h]
    obtain ⟨hleft, hright⟩ := hd.mp h
    constructor
    · intro hxy
      exact ⟨hleft, hright, (reesEquiv P).injective (Option.some.inj hxy)⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  · rw [if_neg h]
    constructor
    · intro hxy
      cases hxy
    · rintro ⟨hleft, hright, _⟩
      exact (h (hd.mpr ⟨hleft, hright⟩)).elim

private theorem exists_targetParam {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    {P : Λ → I → G} (a : WithOne (Rees P)) :
    ∃ u, SameAction P a u := by
  cases a with
  | one => exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  | coe a =>
    obtain ⟨x, rfl⟩ := (reesEquiv P).surjective a
    exact ⟨some x, fun _ => rfl, fun _ => rfl⟩

/-- In the single-block case the Rees carrier itself has a two-sided unit. -/
private theorem localUnit_action {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) [Subsingleton (I × Λ)] :
    ∃ e : Rees P, (∀ x, e * x = x) ∧ (∀ x, x * e = x) := by
  let i := Classical.choice ‹Nonempty I›
  let j := Classical.choice ‹Nonempty Λ›
  refine ⟨⟨(i, j), (P j i)⁻¹⟩, ?_, ?_⟩
  · rintro ⟨⟨row, col⟩, entry⟩
    have h : (row, col) = (i, j) := Subsingleton.elim _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change Rees.mk (P := P) (i, j) ((P j i)⁻¹ * P j i * entry) = Rees.mk (i, j) entry
    rw [inv_mul_cancel, one_mul]
  · rintro ⟨⟨row, col⟩, entry⟩
    have h : (row, col) = (i, j) := Subsingleton.elim _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change Rees.mk (P := P) (i, j) (entry * P j i * (P j i)⁻¹) = Rees.mk (i, j) entry
    rw [mul_assoc, mul_inv_cancel, mul_one]

private theorem exists_sourceParam {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) (u : Option (WishReesElt I Λ G)) :
    ∃ a, IsConjugator (P := P) a ∧ SameAction P a u := by
  cases u with
  | some x => exact ⟨↑(reesEquiv P x), Or.inl WithOne.coe_ne_one, fun _ => rfl, fun _ => rfl⟩
  | none =>
    rcases subsingleton_or_nontrivial (I × Λ) with hs | hn
    · obtain ⟨e, hl, hr⟩ := localUnit_action P
      exact ⟨↑e, Or.inl WithOne.coe_ne_one, fun x => hl (reesEquiv P x),
        fun x => hr (reesEquiv P x)⟩
    · exact ⟨1, Or.inr hn, fun _ => rfl, fun _ => rfl⟩

private noncomputable def innGraphHom {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) :
    Inn P →* WishReesRelation (WishReesElt I Λ G) :=
  (graphHom P).comp (Inn P).subtype

private theorem graph_range {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) :
    MonoidHom.mrange (innGraphHom P) = wishReesInn P := by
  apply le_antisymm
  · have hmem (f : PartialMaps (Rees P)) (hf : f ∈ Inn P) :
        graphHom P f ∈ wishReesInn P := by
      change f ∈ Submonoid.closure {g | ∃ a b, IsConjugator (P := P) a ∧
        IsConjugator (P := P) b ∧ g = generator a b} at hf
      induction hf using Submonoid.closure_induction with
      | mem g hg =>
        obtain ⟨a, b, _, _, rfl⟩ := hg
        obtain ⟨u, hu⟩ := exists_targetParam a
        obtain ⟨v, hv⟩ := exists_targetParam b
        rw [generator_graph hu hv]
        exact WishReesInnMember.generator u v
      | one =>
        rw [map_one]
        exact (wishReesInn P).one_mem
      | mul g h _ _ hg hh =>
        rw [map_mul]
        exact (wishReesInn P).mul_mem hg hh
    rintro _ ⟨f, rfl⟩
    exact hmem f.val f.property
  · intro f hf
    change WishReesInnMember P f at hf
    induction hf with
    | unit => exact (MonoidHom.mrange (innGraphHom P)).one_mem
    | generator u v =>
      obtain ⟨a, ha, hau⟩ := exists_sourceParam P u
      obtain ⟨b, hb, hbv⟩ := exists_sourceParam P v
      have hm : generator a b ∈ Inn P :=
        Submonoid.subset_closure ⟨a, b, ha, hb, rfl⟩
      exact ⟨⟨generator a b, hm⟩, generator_graph hau hbv⟩
    | mul _ _ hf hg => exact (MonoidHom.mrange (innGraphHom P)).mul_mem hf hg
    | reverse _ hf =>
      obtain ⟨g, rfl⟩ := hf
      exact ⟨g⁻¹, graph_reverse g.val⟩

private noncomputable def innEquiv {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) : Inn P ≃* ↥(wishReesInn P) :=
  (MulEquiv.ofBijective (innGraphHom P).mrangeRestrict
    ⟨fun _ _ h => Subtype.ext (graphHom_injective P (congrArg Subtype.val h)),
      MonoidHom.mrangeRestrict_surjective _⟩).trans
    (MulEquiv.submonoidCongr (graph_range P))

private theorem innEquiv_inv {I : Type*} {Λ : Type*} {G : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (P : Λ → I → G) (f : Inn P) :
    innEquiv P f⁻¹ = (innEquiv P f)⁻¹ := by
  apply Subtype.ext
  exact graph_reverse f.val

private theorem inverseGeneration_of_equiv {M N : Type*} [Monoid M] [Inv M]
    [Monoid N] [Inv N] (e : M ≃* N) (he : ∀ x, e x⁻¹ = (e x)⁻¹)
    (h : ∃ A : Set M, A.Finite ∧ ∀ S : Submonoid M, A ⊆ S →
      (∀ f ∈ S, f⁻¹ ∈ S) → S = ⊤) :
    ∃ A : Set N, A.Finite ∧ ∀ S : Submonoid N, A ⊆ S →
      (∀ f ∈ S, f⁻¹ ∈ S) → S = ⊤ := by
  obtain ⟨A, hA, hgen⟩ := h
  refine ⟨e '' A, hA.image _, ?_⟩
  intro S hS hinv
  let T := S.comap e.toMonoidHom
  have hT : T = ⊤ := by
    apply hgen T
    · intro a ha
      exact hS ⟨a, ha, rfl⟩
    · intro a ha
      change e a⁻¹ ∈ S
      rw [he]
      exact hinv (e a) ha
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := e.surjective y
  change x ∈ T
  simp [hT]

-- These are the derivation rules of the pinned quotient.
open private InverseTerm.setoid in InverseTerm.Presentation
open private InverseTerm.Rel in InverseTerm.setoid
open private InverseTerm.Law in InverseTerm.Rel.law

private noncomputable def translateTerm {A : Type*} : WishReesTerm A → InverseTerm A
  | .gen a => .gen a
  | .unit => .unit
  | .prod x y => .prod (translateTerm x) (translateTerm y)
  | .reverse x => .reverse (translateTerm x)

private noncomputable def restoreTerm {A : Type*} : InverseTerm A → WishReesTerm A
  | .gen a => .gen a
  | .unit => .unit
  | .prod x y => .prod (restoreTerm x) (restoreTerm y)
  | .reverse x => .reverse (restoreTerm x)

private theorem restore_translate {A : Type*} (x : WishReesTerm A) : restoreTerm (translateTerm x) = x := by
  induction x <;> simp [translateTerm, restoreTerm, *]

private theorem translate_restore {A : Type*} (x : InverseTerm A) : translateTerm (restoreTerm x) = x := by
  induction x <;> simp [translateTerm, restoreTerm, *]

private noncomputable def termEquiv (A : Type*) : WishReesTerm A ≃ InverseTerm A where
  toFun := translateTerm
  invFun := restoreTerm
  left_inv := restore_translate
  right_inv := translate_restore

private noncomputable def termPairEquiv (A : Type*) :
    WishReesTerm A × WishReesTerm A ≃ InverseTerm A × InverseTerm A :=
  (termEquiv A).prodCongr (termEquiv A)

private noncomputable def translateRelations {A : Type*} (R : Set (WishReesTerm A × WishReesTerm A)) :
    Set (InverseTerm A × InverseTerm A) :=
  termPairEquiv A '' R

private theorem translateDerivation {A : Type*} {R : Set (WishReesTerm A × WishReesTerm A)}
    {x y : WishReesTerm A} (h : WishReesTermRel R x y) :
    InverseTerm.Rel (translateRelations R) (translateTerm x) (translateTerm y) := by
  induction h with
  | equation h => exact InverseTerm.Rel.equation ⟨_, h, rfl⟩
  | law h =>
    apply InverseTerm.Rel.law
    cases h with
    | unit_left => exact InverseTerm.Law.unit_left _
    | unit_right => exact InverseTerm.Law.unit_right _
    | assoc => exact InverseTerm.Law.assoc _ _ _
    | inv_unit => exact InverseTerm.Law.inv_unit
    | inv_inv => exact InverseTerm.Law.inv_inv _
    | inv_mul => exact InverseTerm.Law.inv_mul _ _
    | regular => exact InverseTerm.Law.regular _
    | commute => exact InverseTerm.Law.commute _ _
  | refl _ => exact InverseTerm.Rel.refl _
  | symm _ ih => exact InverseTerm.Rel.symm ih
  | trans _ _ ih ih' => exact InverseTerm.Rel.trans ih ih'
  | prod _ _ ih ih' => exact InverseTerm.Rel.prod ih ih'
  | reverse _ ih => exact InverseTerm.Rel.reverse ih

private theorem restoreDerivation {A : Type*} {R : Set (WishReesTerm A × WishReesTerm A)}
    {x y : InverseTerm A} (h : InverseTerm.Rel (translateRelations R) x y) :
    WishReesTermRel R (restoreTerm x) (restoreTerm y) := by
  induction h with
  | @equation x y h =>
    change (x, y) ∈ termPairEquiv A '' R at h
    obtain ⟨⟨a, b⟩, hab, he⟩ := h
    have hp : (translateTerm a, translateTerm b) = (x, y) := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    simpa only [restore_translate] using (WishReesTermRel.equation hab : WishReesTermRel R a b)
  | law h =>
    apply WishReesTermRel.law
    cases h with
    | unit_left => exact WishReesLaw.unit_left _
    | unit_right => exact WishReesLaw.unit_right _
    | assoc => exact WishReesLaw.assoc _ _ _
    | inv_unit => exact WishReesLaw.inv_unit
    | inv_inv => exact WishReesLaw.inv_inv _
    | inv_mul => exact WishReesLaw.inv_mul _ _
    | regular => exact WishReesLaw.regular _
    | commute => exact WishReesLaw.commute _ _
  | refl _ => exact WishReesTermRel.refl _
  | symm _ ih => exact WishReesTermRel.symm ih
  | trans _ _ ih ih' => exact WishReesTermRel.trans ih ih'
  | prod _ _ ih ih' => exact WishReesTermRel.prod ih ih'
  | reverse _ ih => exact WishReesTermRel.reverse ih

private noncomputable def presentationEquiv {A : Type*} (R : Set (WishReesTerm A × WishReesTerm A)) :
    WishReesPresentation R ≃* InverseTerm.Presentation (translateRelations R) := by
  let e : WishReesPresentation R ≃ InverseTerm.Presentation (translateRelations R) :=
    Quotient.congr (termEquiv A) (fun x y => by
      change WishReesTermRel R x y ↔
        InverseTerm.Rel (translateRelations R) (translateTerm x) (translateTerm y)
      exact ⟨translateDerivation, fun h => by
        simpa only [restore_translate] using restoreDerivation h⟩)
  exact { e with map_mul' := fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl }

private theorem inversePresentation_iff {M N : Type*} [Monoid M] [Inv M]
    [Monoid N] [Inv N] [InverseMonoidLaws N] (e : N ≃* M) :
    wishReesInverseFP M ↔ InverseMonoidFinitePresentation N := by
  constructor
  · rintro ⟨A, hA, R, hR, ⟨f⟩⟩
    exact ⟨A, hA, translateRelations R, hR.image _,
      ⟨(presentationEquiv R).symm.trans (f.trans e.symm)⟩⟩
  · rintro ⟨A, hA, S, hS, ⟨f⟩⟩
    let R := (termPairEquiv A).symm '' S
    have hR : translateRelations R = S := by
      ext p
      change p ∈ termPairEquiv A '' ((termPairEquiv A).symm '' S) ↔ p ∈ S
      constructor
      · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
        simpa only [Equiv.apply_symm_apply] using hr
      · intro hp
        exact ⟨(termPairEquiv A).symm p, ⟨p, hp, rfl⟩, (termPairEquiv A).apply_symm_apply p⟩
    have g : InverseTerm.Presentation (translateRelations R) ≃* N := by
      rw [hR]
      exact f
    exact ⟨A, hA, R, hS.image _, ⟨(presentationEquiv R).trans (g.trans e)⟩⟩

private theorem wishpool_solution_proof.{u, v, w} : wishpool_target_prop.{u, v, w} := by
  intro I Λ G _ _ _ P
  let e := innEquiv P
  have he (f : Inn P) : e f⁻¹ = (e f)⁻¹ := innEquiv_inv P f
  have he' (f : ↥(wishReesInn P)) : e.symm f⁻¹ = (e.symm f)⁻¹ := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  refine ⟨(isMulFG_congr e).symm.trans (inn_fg_iff P), ?_, ?_, ?_⟩
  · exact ⟨fun h => (inn_inverse_fg_iff P).mp (inverseGeneration_of_equiv e.symm he' h),
      fun h => inverseGeneration_of_equiv e he ((inn_inverse_fg_iff P).mpr h)⟩
  · have hp : wishReesMonoidFP (↥(wishReesInn P)) ↔ MonoidFinitePresentation (Inn P) :=
      (MonoidFinitePresentation.congr e).symm
    exact hp.trans (inn_fp_iff P)
  · exact (inversePresentation_iff e).trans (inn_inverse_fp_iff P)

theorem wishpool_solution.{u_1, u_2, u_3} : wishpool_target_prop.{u_1, u_2, u_3} :=
  wishpool_solution_proof.{u_1, u_2, u_3}

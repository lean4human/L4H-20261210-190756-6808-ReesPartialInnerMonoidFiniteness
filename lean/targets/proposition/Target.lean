import Mathlib

universe u v w

structure WishReesElt (I : Type*) (Λ : Type*) (G : Type*) where
  row : I
  col : Λ
  entry : G

def wishReesMul {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G)
    (x y : WishReesElt I Λ G) : WishReesElt I Λ G :=
  ⟨x.row, y.col, x.entry * P x.col y.row * y.entry⟩

def wishReesLeft {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G)
    (u : Option (WishReesElt I Λ G)) (x : WishReesElt I Λ G) :
    WishReesElt I Λ G :=
  match u with
  | none => x
  | some a => wishReesMul P a x

def wishReesRight {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G)
    (x : WishReesElt I Λ G) (v : Option (WishReesElt I Λ G)) :
    WishReesElt I Λ G :=
  match v with
  | none => x
  | some b => wishReesMul P x b

structure WishReesRelation (X : Type*) where
  graph : X → X → Prop

private theorem wishReesRelation_ext {X : Type*} {f g : WishReesRelation X}
    (h : ∀ x y, f.graph x y ↔ g.graph x y) : f = g := by
  have hgraph : f.graph = g.graph := funext fun x => funext fun y => propext (h x y)
  cases f
  cases g
  cases hgraph
  rfl

instance {X : Type*} : Monoid (WishReesRelation X) where
  one := ⟨fun x y => x = y⟩
  mul f g := ⟨fun x z => ∃ y, f.graph x y ∧ g.graph y z⟩
  one_mul f := by
    apply wishReesRelation_ext
    intro x z
    change (∃ y, x = y ∧ f.graph y z) ↔ f.graph x z
    constructor
    · rintro ⟨y, rfl, h⟩
      exact h
    · intro h
      exact ⟨x, rfl, h⟩
  mul_one f := by
    apply wishReesRelation_ext
    intro x z
    change (∃ y, f.graph x y ∧ y = z) ↔ f.graph x z
    constructor
    · rintro ⟨y, h, rfl⟩
      exact h
    · intro h
      exact ⟨z, h, rfl⟩
  mul_assoc f g h := by
    apply wishReesRelation_ext
    intro x z
    change (∃ b, (∃ a, f.graph x a ∧ g.graph a b) ∧ h.graph b z) ↔
      (∃ a, f.graph x a ∧ ∃ b, g.graph a b ∧ h.graph b z)
    constructor
    · rintro ⟨b, ⟨a, hfa, hgb⟩, hhz⟩
      exact ⟨a, hfa, b, hgb, hhz⟩
    · rintro ⟨a, hfa, b, hgb, hhz⟩
      exact ⟨b, ⟨a, hfa, hgb⟩, hhz⟩

def wishReesReverse {X : Type*} (f : WishReesRelation X) : WishReesRelation X :=
  ⟨fun x y => f.graph y x⟩

def wishReesGenerator {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G)
    (u v : Option (WishReesElt I Λ G)) : WishReesRelation (WishReesElt I Λ G) :=
  ⟨fun x y =>
    wishReesLeft P u (wishReesLeft P v x) = x ∧
    wishReesRight P (wishReesRight P x u) v = x ∧
    wishReesRight P (wishReesLeft P v x) u = y⟩

inductive WishReesInnMember {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G) :
    WishReesRelation (WishReesElt I Λ G) → Prop where
  | unit : WishReesInnMember P 1
  | generator (u v : Option (WishReesElt I Λ G)) :
      WishReesInnMember P (wishReesGenerator P u v)
  | mul {f g} : WishReesInnMember P f → WishReesInnMember P g →
      WishReesInnMember P (f * g)
  | reverse {f} : WishReesInnMember P f → WishReesInnMember P (wishReesReverse f)

def wishReesInn {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G) :
    Submonoid (WishReesRelation (WishReesElt I Λ G)) where
  carrier := {f | WishReesInnMember P f}
  one_mem' := WishReesInnMember.unit
  mul_mem' := fun hf hg => WishReesInnMember.mul hf hg

instance {I : Type*} {Λ : Type*} {G : Type*} [Group G] (P : Λ → I → G) : Inv (↥(wishReesInn P)) where
  inv f := ⟨wishReesReverse f.1, WishReesInnMember.reverse f.2⟩

def wishReesMonoidFP (M : Type*) [Monoid M] : Prop :=
  ∃ (A : Type) (_ : Finite A) (R : Set (FreeMonoid A × FreeMonoid A)),
    R.Finite ∧ Nonempty (PresentedMonoid (fun x y => (x, y) ∈ R) ≃* M)

inductive WishReesTerm (A : Type*) where
  | gen (a : A)
  | unit
  | prod (x y : WishReesTerm A)
  | reverse (x : WishReesTerm A)

inductive WishReesLaw {A : Type*} : WishReesTerm A → WishReesTerm A → Prop
  | unit_left (x) : WishReesLaw (.prod .unit x) x
  | unit_right (x) : WishReesLaw (.prod x .unit) x
  | assoc (x y z) : WishReesLaw (.prod (.prod x y) z) (.prod x (.prod y z))
  | inv_unit : WishReesLaw (.reverse .unit) .unit
  | inv_inv (x) : WishReesLaw (.reverse (.reverse x)) x
  | inv_mul (x y) : WishReesLaw (.reverse (.prod x y)) (.prod (.reverse y) (.reverse x))
  | regular (x) : WishReesLaw (.prod (.prod x (.reverse x)) x) x
  | commute (x y) : WishReesLaw (.prod (.prod x (.reverse x)) (.prod y (.reverse y)))
      (.prod (.prod y (.reverse y)) (.prod x (.reverse x)))

inductive WishReesTermRel {A : Type*} (R : Set (WishReesTerm A × WishReesTerm A)) :
    WishReesTerm A → WishReesTerm A → Prop
  | equation {x y} : (x, y) ∈ R → WishReesTermRel R x y
  | law {x y} : WishReesLaw x y → WishReesTermRel R x y
  | refl (x) : WishReesTermRel R x x
  | symm {x y} : WishReesTermRel R x y → WishReesTermRel R y x
  | trans {x y z} : WishReesTermRel R x y → WishReesTermRel R y z →
      WishReesTermRel R x z
  | prod {x y z w} : WishReesTermRel R x y → WishReesTermRel R z w →
      WishReesTermRel R (.prod x z) (.prod y w)
  | reverse {x y} : WishReesTermRel R x y →
      WishReesTermRel R (.reverse x) (.reverse y)

private def wishReesTermSetoid {A : Type*} (R : Set (WishReesTerm A × WishReesTerm A)) :
    Setoid (WishReesTerm A) :=
  ⟨WishReesTermRel R, ⟨WishReesTermRel.refl, WishReesTermRel.symm, WishReesTermRel.trans⟩⟩

def WishReesPresentation {A : Type*} (R : Set (WishReesTerm A × WishReesTerm A)) :=
  Quotient (wishReesTermSetoid R)

private def wishReesTermMk {A : Type*} {R : Set (WishReesTerm A × WishReesTerm A)}
    (x : WishReesTerm A) : WishReesPresentation R :=
  Quotient.mk _ x

instance {A : Type*} {R : Set (WishReesTerm A × WishReesTerm A)} :
    Monoid (WishReesPresentation R) where
  one := wishReesTermMk .unit
  mul := Quotient.map₂ (fun x y => .prod x y) (fun _ _ hx _ _ hy => WishReesTermRel.prod hx hy)
  one_mul x := Quotient.inductionOn x fun t =>
    Quotient.sound (WishReesTermRel.law (WishReesLaw.unit_left t))
  mul_one x := Quotient.inductionOn x fun t =>
    Quotient.sound (WishReesTermRel.law (WishReesLaw.unit_right t))
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (WishReesTermRel.law (WishReesLaw.assoc a b c))

instance {A : Type*} {R : Set (WishReesTerm A × WishReesTerm A)} :
    Inv (WishReesPresentation R) where
  inv := Quotient.map (fun x => .reverse x) (fun _ _ hx => WishReesTermRel.reverse hx)

def wishReesInverseFP (M : Type*) [Monoid M] [Inv M] : Prop :=
  ∃ (A : Type) (_ : Finite A) (R : Set (WishReesTerm A × WishReesTerm A)),
    R.Finite ∧ Nonempty (WishReesPresentation R ≃* M)

def wishpool_target_prop : Prop :=
  ∀ (I : Type u) (Λ : Type v) (G : Type w) [Group G] [Nonempty I] [Nonempty Λ]
    (P : Λ → I → G),
    let M := ↥(wishReesInn P)
    let H := G ⧸ Subgroup.center G
    (IsMulFG M ↔ Finite I ∧ Finite Λ ∧ IsMulFG H) ∧
    ((∃ A : Set M, A.Finite ∧
      ∀ S : Submonoid M, A ⊆ S → (∀ f ∈ S, f⁻¹ ∈ S) → S = ⊤) ↔
      Finite I ∧ Finite Λ ∧ IsMulFG H) ∧
    (wishReesMonoidFP M ↔ Finite I ∧ Finite Λ ∧ Group.IsFinitelyPresented H) ∧
    (wishReesInverseFP M ↔ Finite I ∧ Finite Λ ∧ Group.IsFinitelyPresented H)

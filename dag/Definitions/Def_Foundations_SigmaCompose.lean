import Definitions.Def_Foundations_Game

/-! # Concurrent two-branch Sigma compositions

Boneh–Shoup v0.6, Theorems 19.18–19.19, pp. 787–789. A prover samples
a commitment and a response strategy before the challenge. A fixed challenge
exposes one entry of that strategy. The disjunction uses additive shares;
pointwise addition on vectors over the two-element field gives the book's XOR.
-/
namespace Foundations.SigmaCompose
open Cslib

structure Protocol (C X Y T Z : Type) where
  rel : X → Y → Prop
  prover : X → Y → PMF (T × (C → Z))
  accept : Y → T → C → Z → Prop
  extract : Y → T → C → Z → C → Z → X
  sim : Y → C → PMF (T × Z)

namespace Protocol
variable {C X Y T Z : Type} (P : Protocol C X Y T Z)
noncomputable def view (x : X) (y : Y) (c : C) := (P.prover x y).map fun a => (a.1,a.2 c)
def Correct := ∀ x y, P.rel x y → ∀ c, ∀ a ∈ (P.view x y c).support, P.accept y a.1 c a.2
def Sound := ∀ y t c z d w, c≠d → P.accept y t c z → P.accept y t d w →
  P.rel (P.extract y t c z d w) y
def HVZK := (∀ y c, ∀ a ∈ (P.sim y c).support, P.accept y a.1 c a.2) ∧
  ∀ x y, P.rel x y → ∀ c, P.sim y c = P.view x y c
theorem correct_of_hvzk (h : P.HVZK) : P.Correct := by
  intro x y hr c a ha
  exact h.1 _ _ _ (h.2 x y hr c ▸ ha)
end Protocol

noncomputable def pair {A B D : Type} (p : PMF A) (q : PMF B) (f : A → B → D) :=
  p.bind fun a => q.map (f a)
theorem pair_map {A B D E : Type} (p : PMF A) (q : PMF B) (f : A → B → D) (g : D → E) :
    (pair p q f).map g=pair p q (fun a b => g (f a b)) := by
  simp only [pair,PMF.map_bind,PMF.map_comp,Function.comp_def]
theorem pair_inputs {A B D E F : Type} (p : PMF A) (q : PMF B) (f : A → D) (g : B → E) (h : D → E → F) :
    pair (p.map f) (q.map g) h = pair p q (fun a b => h (f a) (g b)) := by
  simp only [pair,PMF.bind_map,PMF.map_comp,Function.comp_def]
theorem mem_pair {A B D : Type} {p : PMF A} {q : PMF B} {f : A → B → D} {z : D} :
    z ∈ (pair p q f).support ↔ ∃ a∈p.support, ∃ b∈q.support, f a b=z := by
  simp only [pair,PMF.mem_support_bind_iff,PMF.mem_support_map_iff]

variable {C X Y T Z X' Y' T' Z' : Type}
variable (P : Protocol C X Y T Z) (Q : Protocol C X' Y' T' Z')

def pack (a : T × Z) (b : T' × Z') := ((a.1,b.1),(a.2,b.2))

noncomputable def andP : Protocol C (X × X') (Y × Y') (T × T') (Z × Z') where
  rel x y := P.rel x.1 y.1 ∧ Q.rel x.2 y.2
  prover x y := pair (P.prover x.1 y.1) (Q.prover x.2 y.2) fun a b => ((a.1,b.1),fun c => (a.2 c,b.2 c))
  accept y t c z := P.accept y.1 t.1 c z.1 ∧ Q.accept y.2 t.2 c z.2
  extract y t c z d w := (P.extract y.1 t.1 c z.1 d w.1,Q.extract y.2 t.2 c z.2 d w.2)
  sim y c := pair (P.sim y.1 c) (Q.sim y.2 c) pack

theorem and_view (x : X × X') (y : Y × Y') (c : C) :
    (andP P Q).view x y c = pair (P.view x.1 y.1 c) (Q.view x.2 y.2 c) pack := by
  simp only [Protocol.view,andP,pair_inputs,pair_map,pack]

theorem and_correct (hp : P.Correct) (hq : Q.Correct) : (andP P Q).Correct := by
  intro x y hr c a ha
  rw [and_view,mem_pair] at ha
  obtain ⟨v,hv,w,hw,rfl⟩ := ha
  exact ⟨hp _ _ hr.1 _ _ hv,hq _ _ hr.2 _ _ hw⟩

theorem and_sound (hp : P.Sound) (hq : Q.Sound) : (andP P Q).Sound := by
  intro y t c z d w hn a b
  exact ⟨hp _ _ _ _ _ _ hn a.1 b.1,hq _ _ _ _ _ _ hn a.2 b.2⟩

theorem and_hvzk (hp : P.HVZK) (hq : Q.HVZK) : (andP P Q).HVZK := by
  constructor
  · intro y c a ha
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_pair.mp ha
    exact ⟨hp.1 _ _ _ hv,hq.1 _ _ _ hw⟩
  · intro x y hr c
    rw [and_view,← hp.2 _ _ hr.1 c,← hq.2 _ _ hr.2 c]
    rfl

section Or
variable [AddCommGroup C] [Fintype C] [DecidableEq C]
def triple (c : C) (a : T × Z) (b : T' × Z') := ((a.1,b.1),(c,a.2,b.2))

noncomputable def orP : Protocol C (Sum X X') (Y × Y') (T × T') (C × Z × Z') where
  rel x y := x.elim (fun a => P.rel a y.1) (fun b => Q.rel b y.2)
  prover x y := match x with
    | .inl a => (Probability.PMF.uniformOfFintype C).bind fun d =>
      pair (P.prover a y.1) (Q.sim y.2 d) fun l r => ((l.1,r.1),fun c => (c-d,l.2 (c-d),r.2))
    | .inr b => (Probability.PMF.uniformOfFintype C).bind fun d =>
      pair (P.sim y.1 d) (Q.prover b y.2) fun l r => ((l.1,r.1),fun c => (d,l.2,r.2 (c-d)))
  accept y t c z := P.accept y.1 t.1 z.1 z.2.1 ∧ Q.accept y.2 t.2 (c-z.1) z.2.2
  extract y t c z d w := if z.1=w.1 then .inr (Q.extract y.2 t.2 (c-z.1) z.2.2 (d-w.1) w.2.2)
    else .inl (P.extract y.1 t.1 z.1 z.2.1 w.1 w.2.1)
  sim y c := (Probability.PMF.uniformOfFintype C).bind fun d =>
    pair (P.sim y.1 d) (Q.sim y.2 (c-d)) (triple d)

theorem or_sound (hp : P.Sound) (hq : Q.Sound) : (orP P Q).Sound := by
  intro y t c z d w hn a b
  by_cases hs : z.1=w.1
  · have hd : c-z.1≠d-w.1 := by rw [hs];exact fun eq => hn (sub_left_inj.mp eq)
    simpa only [orP,ite_eq_left hs,Sum.elim_inr] using hq _ _ _ _ _ _ hd a.2 b.2
  · simpa only [orP,ite_eq_right hs,Sum.elim_inl] using hp _ _ _ _ _ _ hs a.1 b.1

private theorem mirror (c : C) {A : Type} (f : C → PMF A) :
    (Probability.PMF.uniformOfFintype C).bind f =
    (Probability.PMF.uniformOfFintype C).bind (fun d => f (c-d)) := by
  let e : C ≃ C := ⟨(c-·),(c-·),by intro a;exact sub_sub_cancel _ _,by intro a;exact sub_sub_cancel _ _⟩
  have h := congrArg (fun μ : PMF C => μ.bind f) (Probability.PMF.uniformOfFintype_map_equiv e)
  refine h.symm.trans ?_
  rw [PMF.bind_map]
  rfl

theorem or_hvzk (hp : P.HVZK) (hq : Q.HVZK) : (orP P Q).HVZK := by
  constructor
  · intro y c a ha
    change a ∈ ((Probability.PMF.uniformOfFintype C).bind _).support at ha
    rw [PMF.mem_support_bind_iff] at ha
    obtain ⟨d,_,hd⟩ := ha
    obtain ⟨l,hl,r,hr,rfl⟩ := mem_pair.mp hd
    exact ⟨hp.1 _ _ _ hl,hq.1 _ _ _ hr⟩
  · intro x y hr c
    cases x with
    | inl x =>
      change P.rel x y.1 at hr
      simp only [orP,Protocol.view,PMF.map_bind,pair_map]
      rw [mirror c]
      congr 1
      funext d
      rw [sub_sub_cancel, hp.2 x y.1 hr]
      unfold Protocol.view
      simp only [pair,PMF.bind_map,Function.comp_def]
      rfl
    | inr x =>
      change Q.rel x y.2 at hr
      simp only [orP,Protocol.view,PMF.map_bind,pair_map]
      congr 1
      funext d
      rw [hq.2 x y.2 hr]
      unfold Protocol.view
      simp only [pair,PMF.map_comp,Function.comp_def,triple]
end Or
end Foundations.SigmaCompose

import Definitions.Def_Foundations_SigmaActiveFork

/-! # OR identification against active probing
Boneh–Shoup v0.6, Theorem 19.22, p. 793. Embed the external public key on
one side and use a freshly generated secret on the other. Witness-independent
probing hides that choice even after the two impersonation runs. -/
namespace Foundations.SigmaOrActive
open Cslib Probability SigmaCompose SigmaImpersonation SigmaSelection SigmaActiveFork
variable {C X Y T Z S : Type} [AddCommGroup C] [Fintype C] [DecidableEq C]
variable (P : Protocol C X Y T Z)
abbrev Attack (C Y T Z S : Type) := Adversary C (Y × Y) (T × T) (C × Z × Z) S 1
variable (A : Attack C Y T Z S) (keygen : PMF (X × Y))
variable (probe : Sum X X → Y × Y → PMF S)

def side : Sum X X → Bool := Sum.elim (fun _ => false) (fun _ => true)
def target (b : Bool) (y : Y × Y) := if b then y.1 else y.2
def payload : Sum X X → X := Sum.elim id id
def place (b : Bool) (k : X × Y) (challenge : Y) : Sum X X × (Y × Y) :=
  if b then (.inr k.1,(challenge,k.2)) else (.inl k.1,(k.2,challenge))

noncomputable def start (b : Bool) (challenge : Y) : PMF ((Y × Y) × S) :=
  keygen.bind fun k => let v := place b k challenge
                       (probe v.1 v.2).map (v.2,·)
noncomputable def coins (b : Bool) :=
  (keygen.map Prod.snd).bind (start keygen probe b)

theorem hidden (valid : ∀ k∈keygen.support,P.rel k.1 k.2)
    (wi : ∀ (l r : X × Y), P.rel l.1 l.2 → P.rel r.1 r.2 →
      probe (.inl l.1) (l.2,r.2)=probe (.inr r.1) (l.2,r.2)) (b : Bool) :
    coins keygen probe b=coins keygen probe false := by
  cases b with
  | false => rfl
  | true =>
    simp only [coins,PMF.bind_map,Function.comp_def,start,place,ite_true,Bool.false_eq_true,ite_false]
    conv_rhs => rw [PMF.bind_comm]
    apply Probability.PMF.bind_congr_on_support
    intro l hl
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    rw [wi l r (valid l hl) (valid r hr)]

def returnWitness (b : Bool) (o : Option ((Y × Y) × Sum X X)) : Option X :=
  o.bind fun a => if side a.2=b then none else some (payload a.2)

noncomputable def inverter (b : Bool) (challenge : Y) : PMF (Option X) :=
  ((Forking.fork (start keygen probe b challenge) (run (orP P P) A)).map
    (recover (r:=1) (orP P P))).map (returnWitness b)

open Classical in
noncomputable def game : PMF Bool :=
  (Probability.PMF.uniformOfFintype Bool).bind fun b =>
  (keygen.map Prod.snd).bind fun y =>
    (inverter P A keygen probe b y).map fun o => o.any fun x => decide (P.rel x y)

open Classical in
theorem point (b : Bool) (y : Y × Y) (w : Sum X X) :
    ((returnWitness b (some (y,w))).any fun x => decide (P.rel x (target b y))) =
    test false b (readLabel (orP P P) side (some (y,w))) := by
  classical
  cases w with
  | inl x => cases b <;> by_cases hx : P.rel x y.1 <;> simp [returnWitness,target,payload,test,readLabel,side,orP,hx]
  | inr x => cases b <;> by_cases hx : P.rel x y.2 <;> simp [returnWitness,target,payload,test,readLabel,side,orP,hx]

theorem start_target (b : Bool) (y : Y) (k : (Y × Y) × S) (hk : k∈(start keygen probe b y).support) :
    target b k.1=y := by
  obtain ⟨l,_,hl⟩ := (PMF.mem_support_bind_iff ..).mp hk
  obtain ⟨s,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hl
  cases b <;> rfl

noncomputable def recoverGame (μ : PMF ((Y × Y) × S)) :=
  (Forking.fork μ (run (orP P P) A)).map (recover (r:=1) (orP P P))

theorem embedded (b : Bool) (y : Y) (k : Y × Y) (w : Sum X X)
    (hw : some (k,w)∈(recoverGame P A (start keygen probe b y)).support) :
    target b k = y := by
  obtain ⟨o,ho,eq⟩ := (PMF.mem_support_map_iff ..).mp hw
  rcases o with _ | ⟨j,a,d⟩
  · cases eq
  · have he : a.1=k := congrArg Prod.fst (Option.some.inj eq)
    obtain ⟨s,hs,h,_,_,_,ha,_⟩ := Forking.mem_support_fork ho
    rw [← he,(successful _ _ ha).1]
    exact start_target keygen probe b y s hs

theorem as_trial :
    game P A keygen probe = trial (fun b => recoverGame P A (coins keygen probe b))
      (readLabel (orP P P) side) false := by
  classical
  unfold game trial
  congr 1
  funext b
  have splitCoins : recoverGame P A (coins keygen probe b) =
      (keygen.map Prod.snd).bind fun y => recoverGame P A (start keygen probe b y) := by
    simp only [coins,recoverGame,Forking.fork,Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.map_bind]
  dsimp only
  rw [splitCoins, PMF.map_bind]
  congr 1
  funext y
  change ((recoverGame P A (start keygen probe b y)).map (returnWitness b)).map _ = _
  rw [PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro o ho
  cases o with
  | none => rfl
  | some a =>
    rw [← embedded P A keygen probe b y a.1 a.2 ho]
    exact point P b a.1 a.2

theorem inversion (hs : P.Sound) (valid : ∀ k∈keygen.support,P.rel k.1 k.2)
    (wi : ∀ (l r : X × Y), P.rel l.1 l.2 → P.rel r.1 r.2 →
      probe (.inl l.1) (l.2,r.2)=probe (.inr r.1) (l.2,r.2)) :
    let ε := (Forking.accept (coins keygen probe false) (run (orP P P) A) true).toReal
    (ε^2 - ε/Fintype.card C)/2 ≤ (game P A keygen probe true).toReal := by
  dsimp only
  rw [as_trial,independent_trial _ false (fun i => congrArg (recoverGame P A) (hidden P keygen probe valid wi i)),
    ENNReal.toReal_mul]
  simp only [read_valid]
  have ht := tight (orP P P) A (or_sound P P hs hs) (coins keygen probe false)
  have hfactor : (factor (I:=Bool) false).toReal = 1/2 := by
    norm_num [factor,ENNReal.toReal_sub_of_le]
  rw [hfactor]
  dsimp only at ht
  simpa [recoverGame,div_eq_mul_inv] using mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ)≤1/2)
theorem honest_inversion (hs : P.Sound) (valid : ∀ k∈keygen.support,P.rel k.1 k.2)
    (wi : ∀ (l r : X × Y), P.rel l.1 l.2 → P.rel r.1 r.2 →
      probe (.inl l.1) (l.2,r.2)=probe (.inr r.1) (l.2,r.2)) :
    let ε := (Forking.accept ((Probability.PMF.uniformOfFintype (Bool)).bind (coins keygen probe)) (run (orP P P) A) true).toReal
    (ε^2 - ε/Fintype.card C)/2 ≤ (game P A keygen probe true).toReal := by
  have hcoins : (Probability.PMF.uniformOfFintype (Bool)).bind (coins keygen probe) = coins keygen probe false := by
    have eq : coins keygen probe = fun _ => coins keygen probe false := funext (hidden P keygen probe valid wi)
    conv_lhs => rw [eq]
    simp
  rw [hcoins]
  exact inversion P A keygen probe hs valid wi
end Foundations.SigmaOrActive

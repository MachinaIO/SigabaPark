import Definitions.Def_Foundations_IDRepeatedGuess
import Definitions.Def_Foundations_SchnorrID_SimSpecOracle
import Definitions.Def_Foundations_SigmaStat
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
/-! # Native marked-session rewinding for the normalized repeated-verifier game
Boneh–Shoup, Lemmas 19.8 and 19.17, pp. 768 and 785. As in the book's
normalized game the prover requests challenges by submitting commitments and
ends by naming a session and a response. All private PTM transitions replay
from the same finite coin tape. The oracle log supplies the selected commitment
even when the attacker outputs only its session number and response. -/
namespace Foundations.IDNamedFork
open SigabaNeo Cslib SigmaProtocol Probability
abbrev W := List Bool
abbrev C (h : ℕ) := Fin h → Bool
structure Pass (Y : Type) where
  key : Y
  t : W
  c : W
  z : W
def ask (h : ℕ) (_ : Fin 1) (t : W) : OracleComp (fun _ : W => C h) W :=
  List.ofFn <$> OracleComp.query t
def program (A : Machine 1) (h : ℕ) (input coins : W) :=
  A.machine.runCoins (ask h) coins input
def evaluate {r h : ℕ} (A : Machine 1) (input coins : W) (v : Fin r → C h) :=
  OracleComp.runWithAnswers (fun _ => false) (program A h input coins) (List.ofFn v)
open Classical in
noncomputable def pass {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (seed : R.Y × W × W) (v : Fin r → C p.chalLen) : Option (Fin r) × Pass R.Y :=
  let a := evaluate A seed.2.1 seed.2.2 v
  match IDRepeatedHost.readSlot (r:=r) a.1 with
  | none => (none,⟨seed.1,[],[],[]⟩)
  | some (j,z) =>
    let t := a.2[j.val]?.getD []
    let c := List.ofFn (v j)
    (if j.val<a.2.length ∧ Accepting p J seed.1 t c z then some j else none,⟨seed.1,t,c,z⟩)
theorem valid {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (A : Machine 1)
    (s : R.Y × W × W) (v : Fin r → C p.chalLen) (j : Fin r) (o : Pass R.Y)
    (ok : pass R p J A s v=(some j,o)) :
    o.key=s.1 ∧ o.c=List.ofFn (v j) ∧ o.t=(evaluate A s.2.1 s.2.2 v).2[j.val]?.getD [] ∧
      Accepting p J o.key o.t o.c o.z := by
  classical
  unfold pass at ok
  dsimp only at ok
  split at ok
  · simp_all
  next i z hm =>
    try dsimp only at ok
    split at ok
    next h =>
      obtain ⟨ij,rfl⟩ := Prod.mk.inj ok
      cases Option.some.inj ij
      exact ⟨rfl,rfl,rfl,h.2⟩
    · simp_all
theorem shared {h r : ℕ} (A : Machine 1) (input coins : W) (j : Fin r) (v v' : Fin r → C h)
    (prior : ∀ i<j,v i=v' i) :
    (evaluate A input coins v).2[j.val]?=(evaluate A input coins v').2[j.val]? := by
  have eq := OracleComp.take_runWithAnswers (fun _ : Fin h => false) (program A h input coins)
    (answers:=List.ofFn v) (answers':=List.ofFn v') (n:=j.val) (by
      refine List.ext_getElem (by simp) fun k hk _ => ?_
      simp only [List.length_take,List.length_ofFn] at hk
      simp only [List.getElem_take,List.getElem_ofFn]
      exact prior _ (Fin.mk_lt_of_lt_val (by omega)))
  simpa [evaluate,List.getElem?_take] using congrArg (fun a : List W => a[j.val]?) eq
noncomputable def seeds {Y : Type} (A : Machine 1) (views : PMF (Y × W)) :=
  views.bind fun k => (uniformWord A.time).map (fun coins => (k.1,k.2,coins))
open Classical in
noncomputable def extractPass {r : ℕ} (R : Relation) (p : Params) (J : Impl sig)
    (q : Option (Fin r × Pass R.Y × Pass R.Y)) : PMF Bool :=
  match q with
  | none => PMF.pure false
  | some (_,a,b) => (SigmaProtocol.extract p J a.key a.t a.c a.z b.c b.z).map (fun w => decide (R.IsWitWord w a.key))
theorem security {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (hs : SpecialSound R p J)
    (A : Machine 1) (views : PMF (R.Y × W)) :
    let run := pass (r:=r) R p J A
    let first := seeds A views
    let ε := (Forking.accept first run true).toReal
    ε^2/r-ε/2^p.chalLen ≤ ((Forking.fork first run).bind (extractPass R p J) true).toReal := by
  classical
  intro run first ε
  have base := Forking.sq_div_sub_le_fork first run
  have card : Fintype.card (C p.chalLen)=2^p.chalLen := by simp [C]
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at base
  apply base.trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  rw [←PMF.bind_pure_comp]
  apply SigmaMachineRewind.mono_bind
  intro o ho
  cases o with
  | none => rfl
  | some q =>
    obtain ⟨j,a,b⟩ := q
    obtain ⟨s,_,v,v',prior,diff,left,right⟩ := Forking.mem_support_fork ho
    obtain ⟨ky,ca,ta,ac⟩ := valid R p J A s v j a left
    obtain ⟨ky',cb,tb,ac'⟩ := valid R p J A s v' j b right
    have eqT : a.t=b.t := ta.trans ((congrArg (fun q : Option W => q.getD []) (shared A _ _ j v v' prior)).trans tb.symm)
    have eqY := ky.trans ky'.symm
    have ne : a.c≠b.c := fun e => diff (List.ofFn_injective (ca.symm.trans (e.trans cb)))
    have sc : IsChal p a.c := by simp [IsChal,ca]
    have sd : IsChal p b.c := by simp [IsChal,cb]
    have cert := hs a.key a.t a.c a.z b.c b.z sc sd ne ac (eqY ▸ eqT ▸ ac')
    have pure := SchnorrID.map_eq_pure_of_const
      (SigmaProtocol.extract p J a.key a.t a.c a.z b.c b.z)
      (fun w => decide (R.IsWitWord w a.key)) true (fun w hw => by simp [cert w hw])
    simp [extractPass,pure]
end Foundations.IDNamedFork

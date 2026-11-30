import Definitions.Def_Foundations_EncryptThenSignStopCost
import Definitions.Def_Foundations_EncryptThenSignTight

/-! # Adaptive signcryption forgery extraction with a tape stopping test

Each protected decryption runs the compiled two-history verifier. The bound
on history storage is needed only along supported continuations and only
until the first stopping signature. -/
namespace Foundations.EncryptThenSignTapeAttack
open SigabaNeo Cslib Cslib.Probability.PMF EncryptThenSignIntegrity
open EncryptThenSignStop (Query Answer respond update)
open EncryptThenSignStopTape (wire)
open EncryptThenSignPublicStop (trip witness outcome)

structure Setup where
  B : ℕ
  T : ℕ
  p : Signature.Params
  s : Impl Signature.sig
  K : Keys

def fits (g : Setup) (q : Query) (l : List CT) := match q with
  | .inr (.inl ct) => (wire ct).length≤g.B ∧ l.length≤g.T ∧ (∀ z∈l,(wire z).length≤g.B) ∧
      (encodeTuple (l.map wire)).length≤g.B ∧ (encodeTuple (l.map Prod.fst)).length≤g.B
  | _ => True

structure Correct (g : Setup) : Prop where
  positive : 1≤g.B
  params : (Signature.paramsWord g.p).length≤g.B
  publicKey : g.K.pkS.length≤g.B
  recipient : g.K.r.length≤g.B
  clock : (g.s.machine Signature.Alg.verify).time≤g.B
  native : ∀ ct : CT,(Signature.verify g.p g.s g.K.pkS (encodeTuple [ct.1,g.K.r]) ct.2).map
    (fun v => decide (v=[true]))=PMF.pure (g.K.verify g.K.pkS (ct.1,g.K.r) ct.2)

noncomputable def bit (M : Machine) (x : List Bool) : ProbComp Bool :=
  (fun w => List.headD w false) <$> M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time x

theorem bitLaw (M : Machine) (x : List Bool) (b : Bool) (h : M.run x=PMF.pure [b]) :
    (bit M x).eval=PMF.pure b := by
  rw [bit,ProbComp.eval_map];change PMF.map _ (M.run x)=_
  rw [h,PMF.pure_map];rfl

noncomputable def probe (g : Setup) (q : Query) (l : List CT) : ProbComp Bool := match q with
  | .inr (.inl ct) =>
    let M := EncryptThenSignStopTape.machine g.B g.T g.p g.s g.K.pkS g.K.r
    let x := encodeTuple [ct.1,ct.2,encodeTuple (l.map wire),encodeTuple (l.map Prod.fst)]
    bit M x
  | _ => pure false

theorem decideTrip (g : Setup) (h : Correct g) (q : Query) (l : List CT) (fit : fits g q l) :
    (probe g q l).eval=PMF.pure (trip g.K q l) := by
  rcases q with x|ct|x|x
  · rfl
  · obtain ⟨hc,hl,hw,hf,hp⟩ := fit
    exact bitLaw (EncryptThenSignStopTape.machine g.B g.T g.p g.s g.K.pkS g.K.r) (encodeTuple [ct.1,ct.2,encodeTuple (l.map wire),encodeTuple (l.map Prod.fst)]) (trip g.K (.inr (.inl ct)) l) (EncryptThenSignStopCost.publicTest g.B g.T g.p g.s g.K ct l h.positive h.params h.publicKey h.recipient h.clock hc hl hw hf hp (h.native ct))
  · rfl
  · rfl

def emit (g : Setup) (q : Query) : Option Signed := match q with
  | .inr (.inl ct) => some ((ct.1,g.K.r),ct.2)
  | _ => none

noncomputable def attack (g : Setup) (b : Bool) : ProbOracleComp Answer Bool → List CT → ProbOracleComp SigReply (Option Signed)
  | .pure _,_ => pure none
  | .liftBind (.inl n) k,l => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => attack g b (k i) l
  | .liftBind (.inr q) k,l => do
    let f ← ProbOracleComp.sample (probe g q l)
    if f then pure (emit g q)
    else respond g.K b l q >>= fun a => attack g b (k a) (update l q a)

def capacity (g : Setup) (b : Bool) : ProbOracleComp Answer Bool → List CT → List Signed → Prop
  | .pure _,_,_ => True
  | .liftBind (.inl _) k,l,s => ∀ i, capacity g b (k i) l s
  | .liftBind (.inr q) k,l,s => fits g q l ∧ (trip g.K q l=false →
    ∀ z∈(ProbOracleComp.runWith (signing g.K) (respond g.K b l q) s).support,
      capacity g b (k z.1) (update l q z.1) z.2)

theorem simulation (g : Setup) (h : Correct g) (b : Bool) (A : ProbOracleComp Answer Bool) (l : List CT)
    (s : List Signed) (fit : capacity g b A l s) :
    ProbOracleComp.runWith (signing g.K) (attack g b A l) s =
      ProbOracleComp.runWith (signing g.K) (EncryptThenSignPublicStop.attack g.K b A l) s := by
  induction A using ProbOracleComp.induction generalizing l s with
  | pure v => rfl
  | sample_bind n k ih =>
    rw [show attack g b (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) l = _ from attack.eq_2 ..,
      show EncryptThenSignPublicStop.attack g.K b (ProbOracleComp.sample (ProbComp.unifFin n) >>= k) l = _ from EncryptThenSignPublicStop.attack.eq_2 ..]
    simp only [ProbOracleComp.runWith_sample_bind]
    apply bind_congr_on_support; intro i _
    exact ih i l s (fit i)
  | query_bind q k ih =>
    obtain ⟨ok,rest⟩ := fit
    rw [show attack g b (ProbOracleComp.query q >>= k) l = _ from attack.eq_3 ..,
      ProbOracleComp.runWith_sample_bind,decideTrip g h q l ok,PMF.pure_bind,
      show EncryptThenSignPublicStop.attack g.K b (ProbOracleComp.query q >>= k) l = _ from EncryptThenSignPublicStop.attack.eq_3 ..]
    cases ht : trip g.K q l with
    | true =>
      rcases q with x|ct|x|x <;> try contradiction
      simp only [witness,ht,ite_true,emit]
    | false =>
      have e : witness g.K q l=none := by
        have he := EncryptThenSignPublicStop.witness_none g.K q l
        cases hh : witness g.K q l <;> simp_all
      simp only [e,Bool.false_eq_true,ite_false,ProbOracleComp.runWith_bind]
      apply bind_congr_on_support;intro z hz
      exact ih z.1 _ _ (rest ht z hz)

theorem success (g : Setup) (h : Correct g) (b : Bool) (A : ProbOracleComp Answer Bool)
    (s : List Signed) (fit : capacity g b A (recipientLog g.K s) s) :
    (ProbOracleComp.runWith (signing g.K) (attack g b A (recipientLog g.K s)) s).map
      (fun z => sigWins g.K z.2 z.1) = outcome g.K b A (recipientLog g.K s) false := by
  rw [simulation g h b A _ s fit]
  exact EncryptThenSignPublicStop.stopped g.K b A s
noncomputable def forger (g : Setup) (A : ProbOracleComp Answer Bool) : ProbOracleComp SigReply (Option Signed) :=
  ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun b => attack g b A []

theorem tight (g : Setup) (h : Correct g) (A : ProbOracleComp Answer Bool) (fit : ∀ b,capacity g b A [] []) :
    |EncryptThenSignStop.realOne g.K false A - EncryptThenSignStop.realOne g.K true A| ≤
      |EncryptThenSignStop.ccaOne g.K false (EncryptThenSignFair.monitor g.K A []) -
        EncryptThenSignStop.ccaOne g.K true (EncryptThenSignFair.monitor g.K A [])| +
      (((ProbOracleComp.runWith (signing g.K) (forger g A) []).map fun z => sigWins g.K z.2 z.1) true).toReal := by
  have eq : ProbOracleComp.runWith (signing g.K) (forger g A) [] =
      ProbOracleComp.runWith (signing g.K) (EncryptThenSignTight.forger g.K A) [] := by
    simp only [forger,EncryptThenSignTight.forger,ProbOracleComp.runWith_sample_bind]
    apply bind_congr_on_support;intro b _
    exact simulation g h b A [] [] (fit b)
  rw [eq];exact EncryptThenSignTight.security g.K A
end Foundations.EncryptThenSignTapeAttack

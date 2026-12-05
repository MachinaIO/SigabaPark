import Definitions.Def_Foundations_BonehFranklinEagerCipher

/-! The private challenge bit is supplied solely by the cipher oracle.
The public header is drawn internally, and extraction and public hash
responses are determined by the same table in both cipher worlds. -/
namespace Foundations.BonehFranklin.CipherClient
open SigabaNeo Cslib IndexedSimulator EagerCipher
open ROM (Word)

open BonehBoyen.CipherHybrid
abbrev Game := IBE.GameState

noncomputable def plan (P : CP) (p : IBE.Params) (a : ℕ) (tab : Table P p) : Plan Game := fun q s => do
  let ρ ← ProbComp.uniform (Fin P.val.q)
  bfPlan P.val p a (value P p tab) (P.val.g2 ρ.val) q s

noncomputable def simple (P : CP) (p : IBE.Params) (C : Components) (b : Bool)
    (a : ℕ) (tab : Table P p) (key : Word) (q : Port) (s : Game) : PMF (Word × Game) :=
  if q.1=2 then PMF.pure (value P p tab q.2,s)
  else if q.1=0 then
    if IBE.IsId p q.2 ∧ q.2∉s.targets then
      PMF.pure (P.val.curve.encPoint (P.val.curve.smul a (readPoint P.val (value P p tab q.2))),
        {s with keyed:=s.keyed++[q.2]}) else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧
        m.length=n.length ∧ i∉s.keyed ∧ j∉s.keyed then
        (BLSGroupROM.uniformScalar P).bind fun ρ =>
          (Cipher.enc C.cipherParams C.cipher key (if b then n else m)).map fun ct =>
            (encodeTuple [P.val.g2 ρ.val,ct],{s with challenged:=true,targets:=[i,j]})
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)

def tag (s : Game) := (s,s.challenged)
theorem eager_step (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (u : Pairing.TwistPoint)
    (a : ℕ) (tab : Table P p) (key : Word) (q : Port) (s : Game) :
    (simple P p C b a tab key q s).map (Prod.map id (·,tab)) =
      Adaptive.reply P.val p (UniformEndpoint.fixed C key) (query P p) b u a q (s,tab) := by
  by_cases pub : q.1=2
  · simp [simple,Adaptive.reply,pub,query]
  by_cases ext : q.1=0
  · by_cases ok : IBE.IsId p q.2 ∧ q.2∉s.targets <;> simp [simple,Adaptive.reply,pub,ext,ok,query]
  simp only [simple,Adaptive.reply,pub,ext,ite_false]
  cases h : IBE.parsePrivate q.2 with
  | none => simp
  | some z =>
    rcases z with ⟨i,m,j,n⟩
    dsimp only
    split <;> simp [query,UniformEndpoint.fixed,UniformEndpoint.eval,BLSReference.scalar_law P,
      PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,PMF.map,Pairing.Params.g2]

theorem forward_step (P : CP) (p : IBE.Params) (C : Components) (b : Bool)
    (a : ℕ) (tab : Table P p) (key : Word) (q : Port) (s : Game)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    (simple P p C b a tab key q s).map (Prod.map id tag) =
      handler C.cipherParams C.cipher b key (plan P p a tab) q (tag s) := by
  have bi (w : Word) : (if IBE.IsId p w then value P p tab w else [])=value P p tab w := by
    by_cases ok : IBE.IsId p w <;> simp [value,ok]
  simp only [handler,plan,ProbComp.eval_bind,ProbComp.eval_uniform]
  by_cases pub : q.1=2
  · simp [bfPlan,simple,pub,bi,direct,tag]
  by_cases ext : q.1=0
  · by_cases good : IBE.IsId p q.2 ∧ q.2∉s.targets <;> simp [bfPlan,simple,pub,ext,good,direct,tag]
  simp only [simple,bfPlan,pub,ext,ite_false]
  cases h : IBE.parsePrivate q.2 with
  | none => simp [direct,tag]
  | some z =>
    rcases z with ⟨i,m,j,n⟩;dsimp only
    by_cases ok : IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.keyed ∧ j∉s.keyed
    · have hm := messages m ok.2.2.1
      have hn := messages n ok.2.2.2.1
      cases done : s.challenged <;> simp [ok,done,direct,tag,legal,hm,hn,ok.2.2.2.2.1,BLSGroupROM.uniformScalar,
        PMF.map_bind,PMF.map_comp,Function.comp_def]
    · simp [ok,direct,tag]

noncomputable def program (P : CP) (p : IBE.Params) (C : Components) (a : ℕ) (tab : Table P p)
    (A : Machine 3) (input : Word) :=
  client C.cipherParams (plan P p a tab) (A.machine.runOracle A.time input) ({} : Game)

theorem trial_law (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (u : Pairing.TwistPoint)
    (a : ℕ) (A : Machine 3) (input key : Word) (tab : Table P p)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    EagerCipher.trial P p (UniformEndpoint.fixed C key) b u a A input tab =
      (ProbOracleComp.runWith (Cipher.ssOracle C.cipherParams C.cipher b key) (program P p C a tab A input) false).map
        (fun r => (r.1.1,r.1.2.1)) := by
  let X := A.machine.runOracle A.time input
  let start : Game := {}
  have e := ProbOracleComp.runWith_map_state (simple P p C b a tab key) (Adaptive.reply P.val p (UniformEndpoint.fixed C key) (query P p) b u a) (fun s => (s,tab)) (eager_step P p C b u a tab key) X start
  have f := ProbOracleComp.runWith_map_state (simple P p C b a tab key) (handler C.cipherParams C.cipher b key (plan P p a tab)) tag (fun q s => forward_step P p C b a tab key q s messages) X start
  have rel := BonehBoyen.CipherHybrid.adaptive C.cipherParams C.cipher b key (plan P p a tab) X start
  have ee := congrArg (PMF.map (visible (S:=Table P p))) e
  have ff := congrArg (PMF.map (visible (S:=Bool))) f
  have rr := congrArg (PMF.map (visible (S:=Bool))) rel
  simp only [PMF.map_comp] at ee ff rr
  exact ee.symm.trans (ff.trans rr.symm)

noncomputable def world (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) :=
  (uniformWord C.cipherParams.keyLen).bind fun key => (setup P.val).bind fun ks =>
    (Probability.PMF.pi (fun _ : EagerCipher.Id p => BLSGroupROM.uniformScalar P)).bind fun tab =>
      (ProbOracleComp.runWith (Cipher.ssOracle C.cipherParams C.cipher b key)
        (program P p C ks.2 tab A (encodeTuple [IBE.paramsWord p,P.val.encTwist ks.1])) false).map
        (fun r => (r.1.1,r.1.2.1))

theorem native (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    (UniformEndpoint.native P p C b A C.cipherParams.keyLen).map EagerCipher.visible = world P p C b A := by
  unfold UniformEndpoint.native privacyExp world
  simp only [PMF.map_bind,EagerCipher.adaptive]
  apply RSATDF.MachAssembly.bind_congr_support; intro key _
  apply RSATDF.MachAssembly.bind_congr_support; intro ks _
  apply RSATDF.MachAssembly.bind_congr_support; intro tab _
  apply trial_law
  exact messages

theorem endpoint (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) (H : ℕ)
    (messages : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m)
    (E : Word × IBE.GameState → Prop) (legal : ∀ z, E z → ∃ i, z.2.targets[if b then 1 else 0]?=some i) :
    prob (TicketExperiment.keyGame P p C b A H C.cipherParams.keyLen true)
        (fun z => z.2.stopped=false ∧ E (z.1,z.2.native)) =
      prob (world P p C b A) E / (A.time+1 : ℕ) := by
  rw [←native P p C b A messages]
  have h := UniformEndpoint.event P p C b A H C.cipherParams.keyLen (fun t => E (t.1,t.2.1))
    (fun t he => legal (t.1,t.2.1) he)
  unfold prob at h ⊢
  rw [PMF.toOuterMeasure_map_apply]
  exact h
end Foundations.BonehFranklin.CipherClient

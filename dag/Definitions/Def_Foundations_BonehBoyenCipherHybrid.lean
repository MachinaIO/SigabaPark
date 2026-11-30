import Definitions.Def_Foundations_BonehBoyenPuncturedPoints
import Definitions.Def_Foundations_BonehFranklinAdaptive
import Definitions.Def_Foundations_CPACipher

/-! # One-challenge cipher hybrid for pairing IBE
An adaptive three-channel client can be interpreted against the native
one-channel cipher challenger. The interpreter privately samples the
scheme's local responses, and forwards precisely the legal challenge pair.
The same interpreter runs in both cipher experiments.
-/
namespace Foundations.BonehBoyen.CipherHybrid
open SigabaNeo Cslib
abbrev Port := Fin 3 × Word
abbrev Reply := fun _ : Port => Word
abbrev CReply := fun _ : Fin 1 × Word => Word

inductive Action (S : Type) where
  | localReply (answer : Word) (next : S)
  | challenge (m n : Word) (wrap : Word → Word) (next : S)

def legal (p : Cipher.Params) (done : Bool) (m n : Word) :=
  done=false ∧ Cipher.IsMsg p m ∧ Cipher.IsMsg p n ∧ m.length=n.length
instance (p : Cipher.Params) (d : Bool) (m n : Word) : Decidable (legal p d m n) := by
  unfold legal;infer_instance

def forward {S : Type} (p : Cipher.Params) (s : S × Bool) :
    Action S → ProbOracleComp CReply (Word × S × Bool)
  | .localReply w s' => pure (w,s',s.2)
  | .challenge m n wrap s' =>
    if legal p s.2 m n then (fun c => (wrap c,s',true)) <$>
      ProbOracleComp.query (0,encodeTuple [m,n])
    else pure ([],s)

noncomputable def direct {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (bit : Bool)
    (key : Word) (s : S × Bool) : Action S → PMF (Word × S × Bool)
  | .localReply w s' => PMF.pure (w,s',s.2)
  | .challenge m n wrap s' =>
    if legal p s.2 m n then (Cipher.enc p I key (if bit then n else m)).map (fun c => (wrap c,s',true))
    else PMF.pure ([],s)

def liftState {S : Type} (s : S × Bool) := (s,s.2)

theorem forward_law {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (k : Word)
    (s : S × Bool) (act : Action S) :
    (ProbOracleComp.runWith (Cipher.ssOracle p I b k) (forward p s act) s.2).map
      (fun r => (r.1.1,r.1.2,r.2)) = (direct p I b k s act).map (Prod.map id liftState) := by
  rcases s with ⟨s,d⟩
  cases act with
  | localReply w s' => simp [liftState,direct,forward]
  | challenge m n wrap s' =>
    by_cases h : legal p d m n
    · rcases h with ⟨rfl,hm,hn,hlen⟩
      have dec : decodeArgs 2 (encodeTuple [m,n])=some [m,n] := CPACipher.decodeArgs_encodeTuple [m,n]
      simp [legal,hm,hn,hlen,liftState,direct,forward,ProbOracleComp.runWith_map,Cipher.ssOracle,
        dec,PMF.map_comp,Function.comp_def]
    · simp [direct,forward,h,liftState]

abbrev Plan (S : Type) := Port → S → ProbComp (Action S)
def inner {S : Type} (p : Cipher.Params) (plan : Plan S) (q : Port) (s : S × Bool) :=
  ProbOracleComp.sample (plan q s.1) >>= forward p s

def client {S α : Type} (p : Cipher.Params) (plan : Plan S) (P : ProbOracleComp Reply α) (s : S) :=
  (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))) (inner p plan)) P).run (s,false)

noncomputable def handler {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (bit : Bool)
    (k : Word) (plan : Plan S) (q : Port) (s : S × Bool) :=
  (plan q s.1).eval.bind (direct p I bit k s)

theorem adaptive {S α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (bit : Bool)
    (k : Word) (plan : Plan S) (P : ProbOracleComp Reply α) (s : S) :
    (ProbOracleComp.runWith (Cipher.ssOracle p I bit k) (client p plan P s) false).map Prod.fst =
      ProbOracleComp.runWith (handler p I bit k plan) P (s,false) := by
  let joint := fun (q : Port) (z : (S × Bool) × Bool) =>
    (ProbOracleComp.runWith (Cipher.ssOracle p I bit k) (inner p plan q z.1) z.2).map
      (fun r => (r.1.1,r.1.2,r.2))
  have step (q : Port) (z : S × Bool) :
      ((handler p I bit k plan) q z).map (Prod.map id liftState) = joint q (liftState z) := by
    simp only [handler,joint,liftState,inner,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    exact congrArg _ (funext fun act => (forward_law p I bit k z act).symm)
  have h := ProbOracleComp.runWith_map_state (handler p I bit k plan) joint liftState step P (s,false)
  rw [client,ProbOracleComp.runWith_run_interpret,PMF.map_comp]
  have he := congrArg (PMF.map (fun r : α × (S × Bool) × Bool => (r.1,r.2.1))) h.symm
  simp only [PMF.map_comp,Function.comp_def,Prod.map_apply,id_eq,liftState,Prod.mk.eta] at he
  exact he.trans (PMF.map_id _)

/-- In the eager ROM final hybrid the hidden hash value is needed only for
extraction. The ciphertext's random key and public header are independent
of the target. The wrapper needs neither the challenge bit nor the cipher key. -/
noncomputable def bfPlan (g : Group) (p : IBE.Params) (a : ℕ) (hash : Word → Word) (header : Word) :
    Plan IBE.GameState := fun q s =>
  if q.1=2 then pure (.localReply (if IBE.IsId p q.2 then hash q.2 else []) s)
  else if q.1=0 then
    if IBE.IsId p q.2 ∧ q.2 ∉ s.targets then
      pure (.localReply (g.curve.encPoint (g.curve.smul a (BonehFranklin.readPoint g (hash q.2))))
        {s with keyed := s.keyed++[q.2]})
    else pure (.localReply [] s)
  else match IBE.parsePrivate q.2 with
  | some (i,m,j,n) =>
    if IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length ∧
        i ∉ s.keyed ∧ j ∉ s.keyed then
      pure (.challenge m n (fun c => encodeTuple [header,c]) {s with challenged:=true,targets:=[i,j]})
    else pure (.localReply [] s)
  | none => pure (.localReply [] s)

/-- Selective IBE retains the selected identity and both keys. Setup and
off-target extraction can consume private coins. The public challenge
header is computed for the selected identity and its public key. -/
noncomputable def bbPlan (p : IBE.Params) (setup : ProbComp (Word × Word))
    (extract : Word → Word → ProbComp Word) (header : Word → Word → Word → Word)
    : Plan IBE.SelState := fun q s =>
  if q.1=IBE.selSelectOp then
    if s.target.isNone ∧ IBE.IsId p q.2 then
      (fun ks => Action.localReply ks.1 {s with target:=some q.2,mpk:=ks.1,msk:=ks.2}) <$> setup
    else pure (.localReply [] s)
  else match s.target with
  | none => pure (.localReply [] s)
  | some id =>
    if q.1=IBE.selKeyOp then
      if IBE.IsId p q.2 ∧ q.2≠id then (fun k => Action.localReply k s) <$> extract s.msk q.2
      else pure (.localReply [] s)
    else match decodeArgs 2 q.2 with
    | some [m,n] =>
      if IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
        pure (.challenge m n (header s.mpk id) {s with challenged:=true})
      else pure (.localReply [] s)
    | _ => pure (.localReply [] s)

end Foundations.BonehBoyen.CipherHybrid

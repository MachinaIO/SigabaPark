import Definitions.Def_Foundations_BonehFranklinCompletedPorts

/-! # Native privacy as the completed three-port experiment
The public ROM, extraction and challenge ports all share the marked cache.
Forgetting the failure indicator and then averaging the reserved hash value
recovers the exact ordinary privacy output, with its native KDF and cipher.
-/
namespace Foundations.BonehFranklin.NativePorts
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

def project (P : CP) (β : S P) (s : IndexedSimulator.State P) :=
  (s.native,((β,s.cache),s.schemeLog,s.publicLog))
def refKey (P : CP) (a : ℕ) (β : S P) (tag : Option (S P)) :=
  P.val.curve.encPoint (P.val.curve.smul a (readPoint P.val (P.val.g1 (tag.getD β).val)))
noncomputable def cipherAt (P : CP) (C : Components) (u : Pairing.TwistPoint)
    (ρ : ℕ) (h m : Word) : PMF Word := do
  let v := P.val.smul2 ρ P.val.gen2
  let z := P.val.pair (readPoint P.val h) (P.val.smul2 ρ u)
  let k ← KDF.eval C.kdfParams C.kdf (P.val.encTwist v) (P.val.encGT z)
  let c ← Cipher.enc C.cipherParams C.cipher k m
  return encodeTuple [P.val.encTwist v,c]
noncomputable def refEnc (P : CP) (C : Components) (u : Pairing.TwistPoint) (β : S P)
    (tag : Option (S P)) (m : Word) :=
  (Pairing.scalar P.val).bind fun ρ => cipherAt P C u ρ (P.val.g1 (tag.getD β).val) m
def pointTicket (P : CP) (β : S P) : Ticket := ⟨[],[],P.val.g1 β.val,[],[]⟩

theorem get_law (P : CP) (idx : ℕ) (i : Word) (s : IndexedSimulator.State P) :
    IndexedSimulator.get P idx i s =
      (IndexedSimulator.get P idx i {cache:=s.cache}).map (fun z => (z.1,{s with cache:=z.2.cache})) := by
  cases s with
  | mk n c b l h =>
    cases hit : c.lookup i <;> by_cases now : c.length=idx <;>
      simp [IndexedSimulator.get,hit,now,PMF.map_comp,Function.comp_def]

theorem point_law (P : CP) (β : S P) (tag : Option (S P)) :
    point P (pointTicket P β) tag=P.val.g1 (tag.getD β).val := by cases tag <;> rfl

theorem step (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool)
    (β : S P) (u : Pairing.TwistPoint) (a : ℕ) (q : Fin 3 × Word) (s : IndexedSimulator.State P) :
    (CompletedPorts.reply P p (pointTicket P β) idx b (refKey P a β) (refEnc P C u β) q s).map
      (Prod.map id (project P β)) =
      Adaptive.reply P.val p C (IndexPrivacy.hash P p (ReservedIndex.hidden P idx)) b u a q (project P β s) := by
  have cache (pub : Bool) (i : Word) : (record P pub i s).cache=s.cache := by cases pub <;> rfl
  have eq (pub : Bool) (i : Word) := get_law P idx i (record P pub i s)
  simp only [cache] at eq
  by_cases pub : q.1=2
  · by_cases ok : IBE.IsId p q.2
    · simp only [CompletedPorts.reply,Adaptive.reply,ite_eq_left pub,ite_eq_left ok,IndexPrivacy.hash,project,
        ReservedIndex.hidden,PMF.bind_map,PMF.map_comp,PMF.pure_map,Function.comp_def,point_law]
      rw [eq true q.2,PMF.map_comp]
      rfl
    · simp [CompletedPorts.reply,Adaptive.reply,pub,ok,IndexPrivacy.hash,project,record,IndexPrivacy.logs]
  by_cases ky : q.1=0
  · by_cases ok : IBE.IsId p q.2 ∧ q.2∉s.native.targets
    · simp only [CompletedPorts.reply,Adaptive.reply,project,ite_eq_right pub,ite_eq_left ky,ite_eq_left ok,IndexPrivacy.hash,
        ite_eq_left ok.1,ReservedIndex.hidden,PMF.bind_map,PMF.map_comp,PMF.pure_map,PMF.bind_pure_comp,
        Function.comp_def,refKey]
      rw [eq false q.2,PMF.map_comp]
      rfl
    · simp only [CompletedPorts.reply,Adaptive.reply,project,ite_eq_right pub,ite_eq_left ky,ite_eq_right ok,PMF.pure_map];rfl
  simp only [CompletedPorts.reply,Adaptive.reply,project,ite_eq_right pub,ite_eq_right ky]
  cases parse : IBE.parsePrivate q.2 with
  | none => simp [project]
  | some z =>
    rcases z with ⟨i,m,j,n⟩
    dsimp only
    by_cases ok : s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
        IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed
    · have legal : IBE.IsId p (if b then j else i) := by cases b <;> simp [ok.2.1,ok.2.2.1]
      simp only [ite_eq_left ok,IndexPrivacy.hash,ite_eq_left legal,eq,ReservedIndex.hidden,
        PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
      rfl
    · simp [ok,project]

noncomputable def trial (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool)
    (β : S P) (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) :=
  A.runWith (CompletedPorts.reply P p (pointTicket P β) idx b (refKey P a β) (refEnc P C u β))
    (encodeTuple [IBE.paramsWord p,P.val.encTwist u]) {}

theorem native (P : CP) (p : IBE.Params) (C : Components) (idx : ℕ) (b : Bool) (A : Machine 3) :
    (privacyExp P.val p C b A).map Prod.fst =
      (setup P.val).bind fun k => (BLSGroupROM.uniformScalar P).bind fun β =>
        (trial P p C idx b β k.1 k.2 A).map Prod.fst := by
  rw [IndexPrivacy.output P p C b idx A]
  congr 1;funext k
  congr 1;funext β
  have law := ProbOracleComp.runWith_map_state _ _ (project P β) (step P p C idx b β k.1 k.2)
    (A.machine.runOracle A.time (encodeTuple [IBE.paramsWord p,P.val.encTwist k.1])) {}
  have he := congrArg (PMF.map Prod.fst) law
  simpa only [trial,Machine.runWith,PMF.map_comp,Function.comp_def,Prod.map_apply,id_eq,project] using he.symm
end Foundations.BonehFranklin.NativePorts

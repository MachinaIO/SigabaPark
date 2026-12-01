import Definitions.Def_Foundations_BonehBoyenProductBound

/-! The selective graph KDF simulator in its uniform-key world is a single
adaptive program against the native cipher challenger. The same program
handles selection, all off-target extractions, and the unique legal encryption
query in the two experiments. -/
namespace Foundations.BonehBoyen.GraphCipher
open SigabaNeo Cslib PuncturedPoints CipherHybrid
abbrev St (P : CP) := Option (F P × Bool)
def done {P : CP} : St P → Bool
  | none => false
  | some t => t.2
def tag {P : CP} (s : St P) := (s,done s)

noncomputable def plan (P : CP) (p : IBE.Params) (decode : Word → Option (F P))
    (κ a w : F P) (x y : Word) : Plan (St P) := fun q s =>
  match s with
  | none =>
    if q.1=IBE.selSelectOp ∧ IBE.IsId p q.2 then match decode q.2 with
      | some i => pure (.localReply (encodeTuple [P.val.g2 a.val,P.val.g2 (κ-a*i).val,P.val.gt w.val]) (some (i,false)))
      | none => pure (.localReply [] none)
    else pure (.localReply [] none)
  | some (i,used) =>
    if q.1=IBE.selKeyOp then match decode q.2 with
      | some j => if IBE.IsId p q.2 ∧ j≠i then do
          let t ← ProbComp.uniform (F P)
          pure (.localReply (encodeTuple [P.val.g1 (w+(a*(j-i)+κ)*t).val,P.val.g1 t.val]) s)
        else pure (.localReply [] s)
      | none => pure (.localReply [] s)
    else if q.1=IBE.selEncOp then match decodeArgs 2 q.2 with
      | some [m,n] => if !used ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
          pure (.challenge m n (fun ct => encodeTuple [x,y,ct]) (some (i,true)))
        else pure (.localReply [] s)
      | _ => pure (.localReply [] s)
    else pure (.localReply [] s)

theorem step (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ a w : F P) (x y key : Word) (b : Bool) (q : Port) (s : St P)
    (msgs : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cp m) :
    (SelectiveKDF.responder P p C decode κ a w x y key b q s).map (Prod.map id tag) =
      handler C.cp C.cipher b key (plan P p decode κ a w x y) q (tag s) := by
  have different : IBE.selEncOp≠IBE.selKeyOp := by decide
  cases s with
  | none =>
    by_cases select : q.1=IBE.selSelectOp ∧ IBE.IsId p q.2 <;> cases hi : decode q.2 <;>
      simp [SelectiveKDF.responder,handler,plan,select,hi,direct,tag,done]
  | some st =>
    rcases st with ⟨i,used⟩
    by_cases ext : q.1=IBE.selKeyOp
    · cases hi : decode q.2 with
      | none => simp [SelectiveKDF.responder,handler,plan,ext,hi,direct,tag,done]
      | some j =>
        by_cases ok : IBE.IsId p q.2 ∧ j≠i <;>
          simp [SelectiveKDF.responder,handler,plan,ext,hi,ok,direct,tag,done,ProbComp.eval_bind,
            PMF.map_comp,PMF.bind_bind,PMF.map,Function.comp_def]
    by_cases enc : q.1=IBE.selEncOp
    · cases parse : decodeArgs 2 q.2 with
      | none => simp [SelectiveKDF.responder,handler,plan,ext,enc,different,parse,direct,tag,done]
      | some ms =>
        rcases ms with _|⟨m,_|⟨n,_|⟨v,vs⟩⟩⟩ <;> try simp [SelectiveKDF.responder,handler,plan,ext,enc,different,parse,direct,tag,done]
        by_cases ok : IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length
        · cases used <;> simp [SelectiveKDF.responder,handler,plan,ext,enc,different,parse,direct,tag,done,
            ok,ok.1,ok.2.1,ok.2.2,msgs m ok.1,msgs n ok.2.1,legal,PMF.map_comp,Function.comp_def]
        · cases used <;> simp [SelectiveKDF.responder,handler,plan,ext,enc,different,parse,direct,tag,done,ok]
    · simp [SelectiveKDF.responder,handler,plan,ext,enc,direct,tag,done]

noncomputable def program (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ a w : F P) (x y : Word) (A : Machine 3) :=
  client C.cp (plan P p decode κ a w x y) (A.machine.runOracle A.time (IBE.paramsWord p)) none

theorem trial (P : CP) (p : IBE.Params) (C : Selective.Components) (decode : Word → Option (F P))
    (κ a w : F P) (x y key : Word) (b : Bool) (A : Machine 3)
    (msgs : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cp m) :
    A.runWith (SelectiveKDF.responder P p C decode κ a w x y key b) (IBE.paramsWord p) none =
      (ProbOracleComp.runWith (Cipher.ssOracle C.cp C.cipher b key)
        (program P p C decode κ a w x y A) false).map (fun z => (z.1.1,z.1.2.1)) := by
  let prog := A.machine.runOracle A.time (IBE.paramsWord p)
  let π := plan P p decode κ a w x y
  have st := ProbOracleComp.runWith_map_state (SelectiveKDF.responder P p C decode κ a w x y key b)
    (handler C.cp C.cipher b key π) tag (fun q s => step P p C decode κ a w x y key b q s msgs) prog none
  have e := adaptive C.cp C.cipher b key π prog none
  have eq := congrArg (PMF.map (fun r : Word × St P × Bool => (r.1,r.2.1))) (st.trans e.symm)
  simp only [PMF.map_comp,Function.comp_def,tag,Prod.mk.eta] at eq
  exact (PMF.map_id _).symm.trans eq

noncomputable def world (P : CP) (p : IBE.Params) (C : Selective.Components)
    (decode : Word → Option (F P)) (κ : F P) (b : Bool) (A : Machine 3) :=
  let U := Probability.PMF.uniformOfFintype (F P)
  (uniformWord C.cp.keyLen).bind fun k => U.bind fun r => U.bind fun a => U.bind fun w =>
    (ProbOracleComp.runWith (Cipher.ssOracle C.cp C.cipher b k)
      (program P p C decode κ a w (P.val.g2 r.val) (P.val.g2 (κ*r).val) A) false).map (fun z => (z.1.1,z.1.2.1))

theorem endpoint (P : CP) (p : IBE.Params) (C : Selective.Components) (H : ℕ)
    (decode : Word → Option (F P)) (κ : F P) (b : Bool) (A : Machine 3)
    (msgs : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cp m) :
    (KDF.challenge (GraphKDF.params P H C.cp.keyLen κ) C.kdf true).bind
      (SelectiveKDF.onTicket (fun _ _ => PMF.pure true) (SelectiveKDF.client P p C decode κ b A)) =
      (world P p C decode κ b A).map some := by
  rw [GraphKDF.adaptive]
  apply congrArg (PMF.map some)
  simp only [SelectiveKDF.matched,SelectiveKDF.keyLaw,ite_true,PMF.bind_const,SelectiveKDF.client,world]
  rw [PMF.bind_comm]
  congr 1;funext key
  congr 1;funext r
  unfold SelectiveKDF.client
  dsimp only
  congr 1;funext a
  congr 1;funext w
  exact trial P p C decode κ a w _ _ key b A msgs
end Foundations.BonehBoyen.GraphCipher

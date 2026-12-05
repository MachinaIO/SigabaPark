import Definitions.Def_Foundations_BonehBoyenCipherHybrid

/-! # Cipher experiment for native selective IBE setup and extraction
The non-challenge ports run the installed IBE machines and preserve their
complete native state. At the challenge port the reduction forwards the pair
to the cipher challenger. Header fixes the independently sampled randomness.
-/
namespace Foundations.BonehBoyen.NativeIBEHybrid
open SigabaNeo Cslib CipherHybrid

noncomputable def call (M : Machine) (w : Word) : ProbComp Word :=
  M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time w
noncomputable def setup (p : IBE.Params) (I : Impl IBE.sig) : ProbComp (Word × Word) :=
  (fun w => ((decodeTuple 2 w).getD 0 [],(decodeTuple 2 w).getD 1 [])) <$>
    call (I.machine IBE.Alg.setup) (encodeTuple [IBE.paramsWord p])
noncomputable def extract (p : IBE.Params) (I : Impl IBE.sig) (sk i : Word) : ProbComp Word :=
  (fun w => (decodeTuple 1 w).getD 0 []) <$>
    call (I.machine IBE.Alg.keyGen) (encodeTuple [IBE.paramsWord p,sk,i])

theorem setup_law (p : IBE.Params) (I : Impl IBE.sig) : (setup p I).eval = IBE.setup p I := by
  simp [setup,call,IBE.setup,out2,Impl.run,Machine.run,ProbComp.eval_map,PMF.map_comp,Function.comp_def]
  rfl
theorem extract_law (p : IBE.Params) (I : Impl IBE.sig) (sk i : Word) :
    (extract p I sk i).eval = IBE.keyGen p I sk i := by
  simp [extract,call,IBE.keyGen,out1,Impl.run,Machine.run,ProbComp.eval_map,PMF.map_comp,Function.comp_def]
  rfl

noncomputable def native (p : IBE.Params) (I : Impl IBE.sig) (c : Cipher.Params) (E : Impl Cipher.sig)
    (header : Word → Word → Word → Word) (b : Bool) (k : Word) (q : Port) (s : IBE.SelState) :=
  if q.1=IBE.selSelectOp ∨ q.1=IBE.selKeyOp then IBE.selOracle p I b q s
  else match s.target,decodeArgs 2 q.2 with
  | some i,some [m,n] =>
    if s.challenged=false ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
      (Cipher.enc c E k (if b then n else m)).map fun z => (header s.mpk i z,{s with challenged:=true})
    else PMF.pure ([],s)
  | _,_ => PMF.pure ([],s)

def rep (s : IBE.SelState) := (s,s.challenged)
theorem step (p : IBE.Params) (I : Impl IBE.sig) (c : Cipher.Params) (E : Impl Cipher.sig)
    (domain : ∀ m, IBE.IsMsg p m → Cipher.IsMsg c m) (h : Word → Word → Word → Word)
    (b : Bool) (k : Word) (q : Port) (s : IBE.SelState) :
    (native p I c E h b k q s).map (Prod.map id rep) =
    handler c E b k (bbPlan p (setup p I) (extract p I) h) q (rep s) := by
  have hs : IBE.selSelectOp ≠ IBE.selKeyOp := by decide
  by_cases select : q.1=IBE.selSelectOp
  · cases ht : s.target <;> by_cases ok : IBE.IsId p q.2 <;>
      simp [native,select,IBE.selOracle,ht,ok,handler,bbPlan,direct,rep,ProbComp.eval_map,setup_law,
        PMF.bind_map,PMF.map_comp,Function.comp_def,PMF.map]
  by_cases key : q.1=IBE.selKeyOp
  · cases ht : s.target with
    | none => simp [native,key,select,Ne.symm hs,IBE.selOracle,ht,handler,bbPlan,direct,rep]
    | some i =>
      by_cases ok : IBE.IsId p q.2 ∧ q.2≠i <;>
        simp [native,key,select,Ne.symm hs,IBE.selOracle,ht,ok,handler,bbPlan,direct,rep,ProbComp.eval_map,
          extract_law,PMF.bind_map,PMF.map_comp,Function.comp_def,PMF.map]
  simp only [native,select,key,false_or,ite_false,handler,bbPlan,rep]
  cases ht : s.target with
  | none => simp [direct,rep]
  | some i =>
    cases hd : decodeArgs 2 q.2 with
    | none => simp [direct,rep]
    | some ms =>
      rcases ms with _|⟨m,_|⟨n,_|⟨rest,tail⟩⟩⟩ <;> try simp [direct,rep]
      by_cases ok : IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length
      · cases used : s.challenged <;> simp [direct,rep,legal,ok,ok.1,ok.2.1,ok.2.2,
          domain _ ok.1,domain _ ok.2.1,used,PMF.map_comp,Function.comp_def]
      · simp [direct,rep,ok,and_assoc]

theorem adaptive (p : IBE.Params) (I : Impl IBE.sig) (c : Cipher.Params) (E : Impl Cipher.sig)
    (domain : ∀ m, IBE.IsMsg p m → Cipher.IsMsg c m) (h : Word → Word → Word → Word)
    (b : Bool) (k : Word) (A : Machine 3) :
    (ProbOracleComp.runWith (Cipher.ssOracle c E b k)
      (client c (bbPlan p (setup p I) (extract p I) h)
        (A.machine.runOracle A.time (IBE.paramsWord p)) {}) false).map (fun r => (r.1.1,r.1.2.1)) =
      A.runWith (native p I c E h b k) (IBE.paramsWord p) {} := by
  have source := CipherHybrid.adaptive c E b k (bbPlan p (setup p I) (extract p I) h)
    (A.machine.runOracle A.time (IBE.paramsWord p)) {}
  have target := ProbOracleComp.runWith_map_state _ _ rep (step p I c E domain h b k)
    (A.machine.runOracle A.time (IBE.paramsWord p)) {}
  have he := congrArg (PMF.map (fun r : Word × IBE.SelState × Bool => (r.1,r.2.1))) (source.trans target.symm)
  simp only [PMF.map_comp,Function.comp_def,Prod.map_apply,id_eq,rep,Prod.mk.eta] at he
  exact he.trans (PMF.map_id _)
end Foundations.BonehBoyen.NativeIBEHybrid

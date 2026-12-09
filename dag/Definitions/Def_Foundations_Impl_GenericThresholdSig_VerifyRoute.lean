import Definitions.Def_Foundations_Impl_GenericThresholdSig_VerifyGate

/-! # Route a bounded verification request or emit a rejection marker -/
namespace Foundations.GenericThresholdSig.VerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM

private theorem length_unframe_le : ∀ w : Word, (unframe w).length ≤ w.length
  | true :: _ :: v => by
    simp only [unframe,List.length_cons]
    have h := length_unframe_le v
    omega
  | [] | [true] | false :: _ => by simp [unframe]

def H (N t b : ℕ) := N+t*(2*b+1)+1
def inputs : List (Fin 42) := [1,2,3,4]
def good (N n t b : ℕ) : Prog 42 := rdL 0 39 (N+1) inputs ⨾ .prim (.copy 5 4) ⨾
  rdN 6 5 39 (N+1) ⨾ rdN 7 5 39 (N+1) ⨾ .prim (.copy 20 6) ⨾ IndexScan.code (IndexScan.indices n) ⨾
    .prim (.copy 30 7) ⨾ ShareTape.code N b t ⨾ gate (H N t b) t

theorem good_run (N n t b : ℕ) (a pk m w : Word) (hx : (encodeTuple [a,pk,m,w]).length ≤ N) :
    run (good N n t b) (inputStore 0 (encodeTuple [a,pk,m,w])) 41 = packet n t b a pk m w := by
  have len := hx
  simp [GGM.length_encodeTuple'] at len
  let s := ld inputs [a,pk,m,w]
  let v := Function.update (Function.update (Function.update s 6 (iw w)) 7 (vw w)) 5 (dropFrame (dropFrame w))
  let st := IndexScan.state v (parsedI n w).2 (parsedI n w).1.length
  have e0 : run (rdL 0 39 (N+1) inputs) (inputStore 0 (encodeTuple [a,pk,m,w])) = s := by
    rw [run_rdL_input inputs (by unfold inputs Reserved; decide) _ [a,pk,m,w] rfl
      (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> omega) _
      (by simp [inputStore]) (by simp [inputStore])
      (by intro i hi; simp [inputs] at hi; rcases hi with rfl|rfl|rfl|rfl <;> simp [inputStore])
      (by intro j hj h0; simp [inputStore,h0])]
    funext j
    by_cases j=38 <;> simp_all [s,inputs,ld,updApp,inputStore]
  have hd := HashSignS.length_dropFrame_le w
  have e1 : run (rdN 6 5 39 (N+1) ⨾ rdN 7 5 39 (N+1)) (Function.update s 5 (s 4)) = v := by
    rw [run_seq,HashSignS.run_rdN_gen (o:=6) (x:=5) (d:=39) (by decide) (by decide) (by decide) _ _
      (by simp [s,inputs,ld,updApp]) (by simp [s,inputs,ld,updApp]; omega),
      HashSignS.run_rdN_gen (o:=7) (x:=5) (d:=39) (by decide) (by decide) (by decide) _ _
      (by simp [s,inputs,ld,updApp]) (by simp [s,inputs,ld,updApp]; omega)]
    funext j
    by_cases j=5 <;> by_cases j=6 <;> by_cases j=7 <;> simp_all [v,s,inputs,ld,updApp,iw,vw,Function.update_apply]
  have e2 : Function.update v (20:Fin 42) (v 6) = IndexScan.state v (iw w) 0 := by
    funext j; by_cases j=20 <;> by_cases j=21 <;> simp_all [IndexScan.state,unary,v,s,inputs,ld,updApp,Function.update_apply]
  have e3 : Function.update st (30:Fin 42) (st 7) = ShareTape.state st (vw w) [] := by
    funext j; by_cases j=30 <;> by_cases j=33 <;> simp_all [ShareTape.state,st,IndexScan.state,v,s,inputs,ld,updApp,Function.update_apply]
  have hrest := HashSignS.length_dropFrame_le w
  have hv := length_unframe_le (dropFrame w)
  have hi := length_unframe_le w
  have hw := PackTape.tuple_len id (shares t b w) b (ShareTape.parts_width b t (vw w))
  simp only [List.map_id_fun,id_eq,List.map_id] at hw
  rw [show (shares t b w).length = t from ShareTape.parts_len ..] at hw
  simp only [good,run_seq,e0,run_prim,Prim.apply]
  simp only [run_seq] at e1
  rw [e1,e2,IndexScan.code_run _ v (by intro j hj; simp at hj; rcases hj with rfl|rfl|rfl|rfl <;> simp [v,s,inputs,ld,updApp])]
  simp only [Nat.zero_add]
  change run (gate _ _) (run (ShareTape.code N b t) (Function.update st 30 (st 7))) 41 = _
  rw [e3,ShareTape.code_run _ _ _ st _ _ (by dsimp [vw]; omega)
    (by simp [st,IndexScan.state,v,s,inputs,ld,updApp]) (by simp [st,IndexScan.state,v,s,inputs,ld,updApp])
    (by simp [st,IndexScan.state,v,s,inputs,ld,updApp])]
  rw [run_gate (H N t b) n t b _ w]
  all_goals first | rfl | simp [ShareTape.state,st,IndexScan.state,v,s,inputs,ld,updApp,shares]
  dsimp [H,iw,shares] at *
  omega

def routeP (N n t b : ℕ) : Prog 42 := .prim (.copy 19 0) ⨾ dropL 19 N ⨾ .ifBlank 19 (good N n t b) lose
noncomputable def routeM (N n t b : ℕ) := boundedM (routeP N n t b) N

end Foundations.GenericThresholdSig.VerifyTape

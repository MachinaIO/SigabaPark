import Definitions.Def_Foundations_Yao_EvalRequest

/-! State update for the re-entrant evaluator. A returned raw token frame is
appended to the wire bank. The next gate is parsed and both tokens are routed;
after the last gate the output projector receives the final bank. -/

namespace Foundations.Yao.EvalDriver

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM Garbling

def advance (n W B : ℕ) : Prog 42 :=
  GateRoute.gate n W ⨾ rdN 5 22 12 (B+1) ⨾ rdN 18 23 12 (B+1) ⨾
  .prim (.copy 13 19) ⨾ frmL 27 B [13,18,3,4,5] ⨾ frmL 41 (10*B+5) [27,8,1,22,23,24,19]

def core (n W B : ℕ) : Prog 42 :=
  mvL 8 16 B ⨾ .ifBlank 1 (frmL 41 (B+1) [24,8]) (advance n W B)

def fields : List (Fin 42) := [16,8,1,22,23,24,19]

noncomputable def machine (n W B : ℕ) :=
  parseM fields (core n W B) (B+1) (14*B+7)

def input (raw bank : List Bool) (gs : GateList) (ts ids : List (List Bool)) (outs pw : List Bool) :=
  encodeTuple [raw,bank,encGates gs,encodeTuple ts,encodeTuple ids,outs,pw]

def state (p : Params) (pw outs : List Bool) (j : ℕ) (ws : List (List Bool)) :
    GateList → List (List Bool) → List (List Bool) → List Bool
  | g::gs, t::ts, id::ids =>
    let A := ws.getD (rd p.inputs j g.1) []
    let B := ws.getD (rd p.inputs j g.2) []
    encodeTuple [encodeTuple [pw,id,A,B,t],encodeTuple ws,encGates gs,encodeTuple ts,encodeTuple ids,outs,pw]
  | _,_,_ => encodeTuple [outs,encodeTuple ws]

/-- Size invariant for the circuit and the remaining tables, gate numbers and bank.
The bound also covers the bank immediately after appending the returned token. -/
structure Fits (B : ℕ) (raw bank : List Bool) (gs : GateList) (ts ids : List (List Bool))
    (outs pw : List Bool) : Prop where
  bank : bank.length + raw.length ≤ B
  gates : (encGates gs).length ≤ B
  tabs : (encodeTuple ts).length ≤ B
  numbers : (encodeTuple ids).length ≤ B
  outputs : outs.length ≤ B
  params : pw.length ≤ B

theorem lf_core (n W B : ℕ) : (core n W B).LoopFree :=
  ⟨lf_mvL ..,lf_frmL ..,GateRoute.lf_gate ..,lf_rdN ..,lf_rdN ..,trivial,lf_frmL ..,lf_frmL ..⟩

theorem cf_core (n W B : ℕ) : (core n W B).CoinFree := by
  have hm := cf_mvL (8 : Fin 42) 16 B
  have hg := GateRoute.cf_gate n W
  have ht := cf_rdN (5 : Fin 42) 22 12 (B+1)
  have hi := cf_rdN (18 : Fin 42) 23 12 (B+1)
  have hf := cf_frmL (27 : Fin 42) B [13,18,3,4,5]
  have hs := cf_frmL (41 : Fin 42) (10*B+5) [27,8,1,22,23,24,19]
  have he := cf_frmL (41 : Fin 42) (B+1) [24,8]
  simp only [Prog.CoinFree] at *
  simp [core,advance,Prog.coinFreeB,hm,hg,ht,hi,hf,hs,he]

private def pre (raw bank : List Bool) (gs : GateList) (ts ids : List (List Bool)) (outs pw : List Bool) :=
  ld fields [raw,bank,encGates gs,encodeTuple ts,encodeTuple ids,outs,pw]

private def loaded (raw bank : List Bool) (gs : GateList) (ts ids : List (List Bool)) (outs pw : List Bool) :=
  Function.update (Function.update (pre raw bank gs ts ids outs pw) 8 (bank ++ raw)) 16 []

private theorem enter (n W B : ℕ) (raw bank : List Bool) (gs : GateList) (ts ids : List (List Bool))
    (outs pw : List Bool) (h : Fits B raw bank gs ts ids outs pw) :
    (machine n W B).run (input raw bank gs ts ids outs pw) =
    PMF.pure (run (.ifBlank 1 (frmL 41 (B+1) [24,8]) (advance n W B))
      (loaded raw bank gs ts ids outs pw) 41) := by
  obtain ⟨hb,hg,ht,hi,ho,hp⟩ := h
  rw [machine,input,run_parseM _ (by unfold Reserved fields; decide) _ (lf_core ..) (cf_core ..) _ _ _ rfl (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) (by
    simp only [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame]
    omega),core,run_seq,run_mvL (by decide)]
  have hr : raw.length ≤ B := by omega
  simp [loaded,pre,fields,ld,updApp,List.take_of_length_le hr,List.drop_eq_nil_iff.mpr hr]

theorem run_done (n W B : ℕ) (raw bank outs pw : List Bool) (ts ids : List (List Bool))
    (h : Fits B raw bank [] ts ids outs pw) :
    (machine n W B).run (input raw bank [] ts ids outs pw) = PMF.pure (encodeTuple [outs,bank ++ raw]) := by
  rw [enter n W B _ _ _ _ _ _ _ h,run_ifBlank,if_pos (by simp [loaded,pre,fields,ld,updApp]),
    run_frmL_full _ _ _ _ (by decide) (by decide) (by
       intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
       rcases ha with rfl | rfl <;> simp [loaded,pre,fields,ld,updApp]
       · exact h.outputs.trans (by omega)
       · exact h.bank.trans (by omega))]
  simp [loaded,pre,fields,ld,updApp]

theorem run_next (p : Params) (n W B j : ℕ) (raw bank outs pw : List Bool)
    (g : ℕ × ℕ) (gs : GateList) (t id : List Bool) (ts ids ws : List (List Bool))
    (hs : Fits B raw bank (g::gs) (t::ts) (id::ids) outs pw)
    (hws : bank ++ raw = encodeTuple ws) (hw : ∀ w ∈ ws, w.length = n)
    (hlen : ws.length = p.inputs+1+j) (hn : n ≤ B) (ha : g.1 ≤ W) (hb : g.2 ≤ W) :
    (machine n W B).run (input raw bank (g::gs) (t::ts) (id::ids) outs pw) =
      PMF.pure (state p pw outs j ws (g::gs) (t::ts) (id::ids)) := by
  let s := loaded raw bank (g::gs) (t::ts) (id::ids) outs pw
  let A := ws.getD (rd p.inputs j g.1) []
  let D := ws.getD (rd p.inputs j g.2) []
  let s1 := Function.update (Function.update (Function.update s (1 : Fin 42) (encGates gs)) 3 A) 4 D
  let s2 := Function.update (Function.update s1 (5 : Fin 42) (s1 5 ++ t)) 22 (encodeTuple ts)
  let s3 := Function.update (Function.update s2 (18 : Fin 42) (s2 18 ++ id)) 23 (encodeTuple ids)
  let s4 := Function.update s3 (13 : Fin 42) (s3 19)
  let q := encodeTuple [pw,id,A,D,t]
  let s5 := Function.update (clrL s4 [13,18,3,4,5]) (27 : Fin 42) q
  have htb := hs.tabs
  have hib := hs.numbers
  have hgb := hs.gates
  simp only [Prog.encodeTuple_cons,List.length_append,MultiTapeTM.length_frame] at htb hib
  rw [encList_cons,List.length_append] at hgb
  change (frame (encGate g)).length + (encGates gs).length ≤ B at hgb
  have htoken (k : ℕ) : (ws.getD (rd p.inputs j k) []).length = n := by
    have hlt := rd_lt p.inputs j k
    rw [List.getD_eq_getElem _ _ (hlen ▸ hlt)]
    exact hw _ (List.getElem_mem ..)
  have hA := htoken g.1
  have hD := htoken g.2
  change A.length = n at hA
  change D.length = n at hD
  have h0 : s 1 ≠ [] := by simp [s,loaded,pre,fields,ld,updApp,encList_cons]
  have hgate : run (GateRoute.gate n W) s = s1 := by
    apply GateRoute.run_gate n W p.inputs j g gs ws s ha hb hw hlen <;> simp [s,loaded,pre,fields,ld,updApp,hws]
  have htab : run (rdN 5 22 12 (B+1)) s1 = s2 := by
    apply run_rdN (by decide) (by decide) (by decide) t (encodeTuple ts) (B+1) s1
    · simp [s1,s,loaded,pre,fields,ld,updApp,Prog.encodeTuple_cons]
    · simp [s1,s,loaded,pre,fields,ld,updApp]
    · omega
  have hid : run (rdN 18 23 12 (B+1)) s2 = s3 := by
    apply run_rdN (by decide) (by decide) (by decide) id (encodeTuple ids) (B+1) s2
    · simp [s2,s1,s,loaded,pre,fields,ld,updApp,Prog.encodeTuple_cons]
    · simp [s2,s1,s,loaded,pre,fields,ld,updApp]
    · omega
  have hdata : s4 13 = pw ∧ s4 18 = id ∧ s4 3 = A ∧ s4 4 = D ∧ s4 5 = t ∧ s4 27 = [] := by
    simp [s4,s3,s2,s1,s,loaded,pre,fields,ld,updApp]
  obtain ⟨h13,h18,h3,h4,h5,h27⟩ := hdata
  have hreq : run (frmL 27 B [13,18,3,4,5]) s4 = s5 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [h13,h18,h3,h4,h5,hA,hD] <;>
        first | exact hs.params | omega)]
    simp [s5,q,h13,h18,h3,h4,h5,h27]
  have hq : q.length ≤ 10*B+5 := by
    have hp := hs.params
    simp only [q,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame]
    omega
  have hout : s5 27 = q ∧ s5 8 = encodeTuple ws ∧ s5 1 = encGates gs ∧ s5 22 = encodeTuple ts ∧
      s5 23 = encodeTuple ids ∧ s5 24 = outs ∧ s5 19 = pw ∧ s5 41 = [] := by
    simp [s5,clrL,s4,s3,s2,s1,s,loaded,pre,fields,ld,updApp,hws]
  obtain ⟨h27',h8,h1,h22,h23,h24,h19,h41⟩ := hout
  have hbank : (encodeTuple ws).length ≤ B := by rw [← hws,List.length_append]; exact hs.bank
  have hfin := run_frmL_full 41 (10*B+5) [27,8,1,22,23,24,19] s5 (by decide) (by decide) (by
    intro a ha
    have ho := hs.outputs
    have hp := hs.params
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h27',h8,h1,h22,h23,h24,h19] <;> omega)
  rw [enter n W B _ _ _ _ _ _ _ hs,run_ifBlank,if_neg h0,advance,run_seq,hgate,run_seq,htab,run_seq,hid]
  change PMF.pure (run (frmL 41 (10*B+5) [27,8,1,22,23,24,19]) (run (frmL 27 B [13,18,3,4,5]) s4) 41) = _
  rw [hreq,hfin]
  simp [state,h41,h27',h8,h1,h22,h23,h24,h19,q,A,D]

theorem count_core (n W B : ℕ) : pcount (core n W B) =
    (2*B+1)+(2*(5*(B+1)+2)+1) + pcount (GateRoute.gate n W) + 2*(8*(B+1)+2)+1+
      (5*(5*B+2)+1)+(7*(5*(10*B+5)+2)+1)+1 := by
  simp only [core,advance,pcount,pcount_mvL,pcount_frmL,pcount_rdN,List.length_cons,List.length_nil]
  ring

theorem cost_machine (n W B : ℕ) : (machine n W B).cost ≤
    KM*(14*B+7+7*(8*(B+1)+2)+pcount (core n W B)+2)^2 :=
  cost_parseM_le fields (lf_core ..) _ _

theorem deterministic_machine (n W B : ℕ) : (machine n W B).Deterministic := by
  apply Kit.deterministic_machineC (XProg.prog (parseP _ _ _))
  have h := cf_core n W B
  have hr := cf_rdL (0 : Fin 42) 39 (B+1) fields
  change (parseP _ _ _).CoinFree
  simp only [Prog.CoinFree] at *
  simp [parseP,Prog.coinFreeB,h,hr]

end Foundations.Yao.EvalDriver

import Definitions.Def_Foundations_Yao_EvalInit
import Definitions.Def_Foundations_Compose

/-! A single re-entrant gate loop. Each iteration constructs point-and-permute
requests from active wire tokens, runs the two shared PRF calls, and extends
the bank by the newly evaluated token. -/

namespace Foundations.Yao.EvalLoop

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeTM Garbling
open EvalDriver

def GoodTable (n : ℕ) (t : List Bool) : Prop :=
  ∃ vs : List (List Bool), vs.length = 4 ∧ (∀ w ∈ vs, w.length = n) ∧ t = encodeTuple vs

noncomputable def body (M : Machine) (k κ ι B : ℕ) :=
  (EvalRequest.machine (κ+1) B).andThenLin (RowMachine.machine M k κ ι)

theorem run_body {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (B n j : ℕ) (g : ℕ × ℕ) (t : List Bool) (ws : List (List Bool))
    (hg : GoodTable (κ+1) t) (hn : κ+1 ≤ B) (hi : ι+3 ≤ B)
    (hp : (PRF.paramsWord (prfParams k κ ι)).length ≤ B)
    (hws : ∀ w ∈ ws, w.length = κ+1) (hlen : ws.length = n+1+j) :
    let A := ws.getD (rd n j g.1) []
    let D := ws.getD (rd n j g.2) []
    let y := gateOut ι n κ F j g t ws
    (body (prf.machine PRF.Alg.eval) k κ ι B).run
      (encodeTuple [PRF.paramsWord (prfParams k κ ι),natBits ι j,A,D,t]) = PMF.pure (frame y) ∧
      y.length = κ+1 := by
  obtain ⟨vs,hv,hvL,rfl⟩ := hg
  intro A D y
  have hwlen (q : ℕ) : (ws.getD (rd n j q) []).length = κ+1 := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ rd_lt n j q)]
    exact hws _ (List.getElem_mem ..)
  have hA : A.length = κ+1 := hwlen _
  have hD : D.length = κ+1 := hwlen _
  cases ea : A with
  | nil => simp [ea] at hA
  | cons a ka =>
    cases ed : D with
    | nil => simp [ed] at hD
    | cons b kb =>
      have hk : ka.length = κ := by simpa [ea] using hA
      have hk' : kb.length = κ := by simpa [ed] using hD
      let i := EvalRequest.rowIndex a b
      have hil : i < vs.length := by cases a <;> cases b <;> simp [i,EvalRequest.rowIndex,hv]
      have hz : (vs.getD i []).length = κ+1 := by
        rw [List.getD_eq_getElem _ _ hil]; exact hvL _ (List.getElem_mem ..)
      have ey : y = xorW (xorW (F ka (pt ι j a b false)) (F kb (pt ι j a b true))) (vs.getD i []) := by
        simp only [y,gateOut,← show A = ws.getD (rd n j g.1) [] from rfl,
          ← show D = ws.getD (rd n j g.2) [] from rfl,ea,ed,List.tail_cons,List.headD_cons,hk,hk',
          ite_true,decodeArgs_encodeTuple' vs hv,Option.getD_some]; rfl
      rw [ey]
      constructor
      · rw [body,Machine.run_andThenLin,EvalRequest.run_machine _ _ _ _ a b ka kb vs hv hvL hp
          (by rw [length_natBits];exact hi) (by omega) (by omega) hn,PMF.pure_bind]
        exact RowMachine.run_machine hc hw ka kb _ _ _ hk hk' (length_pt ..) (length_pt ..) hz
      · rw [length_xorW,length_xorW,fLen_of hc hw _ _ hk (length_pt ..),
          fLen_of hc hw _ _ hk' (length_pt ..),hz,min_self,min_self]

private noncomputable def tick (M R : Machine) (x : List Bool) :=
  (M.run (unframe x)).bind fun w => R.run (frame w ++ dropFrame x)

private def ready (M R : Machine) : ℕ → List Bool → Prop
  | 0,_ => True
  | m+1,x => ∃ u rest, x = frame u ++ rest ∧ ∀ y ∈ (tick M R x).support, ready M R m y

private theorem tuple_snoc (ws : List (List Bool)) (w : List Bool) :
    encodeTuple (ws++[w]) = encodeTuple ws ++ frame w := by
  induction ws with
  | nil => simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  | cons a ws ih => simp [Prog.encodeTuple_cons,ih,List.append_assoc]

/-- Numerical bound for every state field, including the bank after all gates. -/
structure Bound (p : Params) (k κ ι B : ℕ) (outs : List Bool) : Prop where
  token : κ+1 ≤ B
  point : ι+3 ≤ B
  params : (PRF.paramsWord (prfParams k κ ι)).length ≤ B
  bank : nW p*(2*(κ+1)+1) ≤ B
  numbers : p.gates*(2*ι+1) ≤ B
  outputs : outs.length ≤ B

theorem driver_state (p : Params) (k κ ι B j : ℕ) (raw bank outs : List Bool)
    (gs : GateList) (ts ws : List (List Bool))
    (hb : Bound p k κ ι B outs) (hws : bank++raw = encodeTuple ws)
    (hw : ∀ w ∈ ws, w.length = κ+1) (hlen : ws.length = p.inputs+1+j)
    (hj : j+gs.length ≤ p.gates) (ht : ts.length = gs.length)
    (hG : (encGates gs).length ≤ B) (hT : (encodeTuple ts).length ≤ B)
    (hidx : ∀ g ∈ gs, g.1 ≤ nW p ∧ g.2 ≤ nW p) :
    let pw := PRF.paramsWord (prfParams k κ ι)
    let ns := EvalInit.ids ι j gs.length
    (EvalDriver.machine (κ+1) (nW p) B).run (input raw bank gs ts ns outs pw) =
      PMF.pure (state p pw outs j ws gs ts ns) := by
  intro pw ns
  have hf : Fits B raw bank gs ts ns outs pw := by
    constructor
    · rw [← List.length_append,hws,Glue.length_encodeTuple_eq _ _ hw]
      apply (Nat.mul_le_mul_right _ (show ws.length ≤ nW p by unfold nW; omega)).trans hb.bank
    · exact hG
    · exact hT
    · rw [EvalInit.length_schedule]
      exact (Nat.mul_le_mul_right _ (show gs.length ≤ p.gates by omega)).trans hb.numbers
    · exact hb.outputs
    · exact hb.params
  cases gs with
  | nil => simpa [state,hws] using run_done (κ+1) (nW p) B raw bank outs pw ts ns hf
  | cons g gs =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      exact run_next p (κ+1) (nW p) B j raw bank outs pw g gs t (natBits ι j) ts
        (EvalInit.ids ι (j+1) gs.length) ws hf hws hw hlen hb.token (hidx g (by simp)).1 (hidx g (by simp)).2

private theorem simulate {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig}
    {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (B : ℕ) (outs : List Bool) (hb : Bound p k κ ι B outs) (gs : GateList) (ts : List (List Bool))
    (j : ℕ) (ws : List (List Bool)) (hws : ∀ w ∈ ws, w.length = κ+1) (hlen : ws.length = p.inputs+1+j)
    (hj : j+gs.length ≤ p.gates) (ht : ts.length = gs.length)
    (hG : (encGates gs).length ≤ B) (hT : (encodeTuple ts).length ≤ B)
    (idx : ∀ g ∈ gs, g.1 ≤ nW p ∧ g.2 ≤ nW p) (good : ∀ t ∈ ts, GoodTable (κ+1) t) :
    let M := body (prf.machine PRF.Alg.eval) k κ ι B
    let R := EvalDriver.machine (κ+1) (nW p) B
    let pw := PRF.paramsWord (prfParams k κ ι)
    let x := state p pw outs j ws gs ts (EvalInit.ids ι j gs.length)
    let final := evalRec ι p.inputs κ F gs ts j ws
    ready M R gs.length x ∧ Iterate.kpow (tick M R) gs.length x =
      PMF.pure (encodeTuple [outs,encodeTuple final]) ∧
      final.length = ws.length+gs.length ∧ ∀ w ∈ final, w.length = κ+1 := by
  induction gs generalizing ts j ws with
  | nil => simpa [ready,Iterate.kpow,state,evalRec] using hws
  | cons g gs ih =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      let pw := PRF.paramsWord (prfParams k κ ι)
      let M := body (prf.machine PRF.Alg.eval) k κ ι B
      let R := EvalDriver.machine (κ+1) (nW p) B
      let q := encodeTuple [pw,natBits ι j,ws.getD (rd p.inputs j g.1) [],ws.getD (rd p.inputs j g.2) [],t]
      let ns := EvalInit.ids ι (j+1) gs.length
      let rest := encodeTuple [encodeTuple ws,encGates gs,encodeTuple ts,encodeTuple ns,outs,pw]
      let y := gateOut ι p.inputs κ F j g t ws
      let ws' := ws++[y]
      let next := state p pw outs (j+1) ws' gs ts ns
      have hm : M.run q = PMF.pure (frame y) ∧ y.length = κ+1 :=
        run_body hc hw B p.inputs j g t ws (good _ (by simp)) hb.token hb.point hb.params hws hlen
      have hws' : ∀ w ∈ ws', w.length = κ+1 := by
        intro w h
        simp only [ws',List.mem_append,List.mem_singleton] at h
        rcases h with h | rfl
        · exact hws _ h
        · exact hm.2
      have hlen' : ws'.length = p.inputs+1+(j+1) := by simp [ws',hlen]; omega
      have hj' : j+1+gs.length ≤ p.gates := by simp only [List.length_cons] at hj; omega
      have ht' : ts.length = gs.length := by simpa using ht
      have hG' : (encGates gs).length ≤ B := by
        change (frame (encGate g) ++ encGates gs).length ≤ B at hG
        simp only [List.length_append] at hG; omega
      have hT' : (encodeTuple ts).length ≤ B := by
        rw [Prog.encodeTuple_cons,List.length_append] at hT; omega
      have idx' := fun g h => idx g (List.mem_cons_of_mem _ h)
      have hd : R.run (frame (frame y) ++ rest) = PMF.pure next :=
        driver_state p k κ ι B (j+1) (frame y) (encodeTuple ws) outs gs ts ws' hb
          (tuple_snoc ws y).symm hws' hlen' hj' ht' hG' hT' idx'
      have hstep : tick M R (frame q ++ rest) = PMF.pure next := by
        simp only [tick,unframe_frame_append,dropFrame_frame_append,hm.1,PMF.pure_bind,hd]
      have hn := ih ts (j+1) ws' hws' hlen' hj' ht' hG' hT' idx' (fun t h => good t (by simp [h]))
      change ready M R (gs.length+1) (frame q ++ rest) ∧
        Iterate.kpow (tick M R) (gs.length+1) (frame q ++ rest) = _ ∧ _ ∧ _
      refine ⟨⟨q,rest,rfl,?_⟩,?_,?_,hn.2.2.2⟩
      · intro x hx; rw [hstep,PMF.mem_support_pure_iff] at hx; exact hx ▸ hn.1
      · simp only [Iterate.kpow,hstep,PMF.pure_bind]; exact hn.2.1
      · change (evalRec ι p.inputs κ F gs ts (j+1) ws').length = _
        rw [hn.2.2.1]; simp [ws']; omega

noncomputable def loop (p : Params) (k κ ι B : ℕ) (M : Machine) :=
  MLoop.loopMachine (body M k κ ι B) (EvalDriver.machine (κ+1) (nW p) B)
    (OutputRoute.machine (κ+1) (nW p) p.outputs) (EvalDriver.machine (κ+1) (nW p) B).time p.gates

theorem run_loop {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (B : ℕ) (f : Circuit) (hf : IsCircuit p f) (ts ws : List (List Bool))
    (hb : Bound p k κ ι B (OutputRoute.addresses f.outs)) (hws : ∀ w ∈ ws, w.length = κ+1)
    (hlen : ws.length = p.inputs+1) (ht : ts.length = f.gates.length)
    (hG : (encGates f.gates).length ≤ B) (hT : (encodeTuple ts).length ≤ B)
    (good : ∀ t ∈ ts, GoodTable (κ+1) t) :
    let pw := PRF.paramsWord (prfParams k κ ι)
    let x := state p pw (OutputRoute.addresses f.outs) 0 ws f.gates ts (EvalInit.ids ι 0 f.gates.length)
    let final := evalRec ι p.inputs κ F f.gates ts 0 ws
    x.length ≤ (EvalDriver.machine (κ+1) (nW p) B).time → (loop p k κ ι B (prf.machine PRF.Alg.eval)).run x =
      PMF.pure (frame (encodeTuple (f.outs.map fun i => final.getD i []))) := by
  intro pw x final hx
  let M := body (prf.machine PRF.Alg.eval) k κ ι B
  let R := EvalDriver.machine (κ+1) (nW p) B
  have h := simulate hc hw B _ hb f.gates ts 0 ws hws (by simpa using hlen) (by simp [hf.1])
    ht hG hT (fun g hg => ⟨(hf.2.1 g hg).1.le,(hf.2.1 g hg).2.le⟩) good
  have hl : final.length = nW p := by change (evalRec ..).length = _; rw [h.2.2.1,hlen,hf.1]
  have hne : final ≠ [] := by intro he; simp [he,nW] at hl; omega
  rw [loop, ← hf.1,MLoop.run_loopMachine (tick M R) (ready M R) (fun m x hx => by
    obtain ⟨q,r,rfl,_⟩ := hx; exact ⟨q,r,rfl,by simp [tick,M,R]⟩) (fun m x hx => by
    obtain ⟨_,_,_,hh⟩ := hx; exact hh) _ _ _ h.1 hx, h.2.1, PMF.pure_bind,← hf.2.2.1]
  exact OutputRoute.run_machine _ _ final f.outs h.2.2.2 hne hl.le (fun i hi => hl ▸ hf.2.2.2 i hi)

end Foundations.Yao.EvalLoop

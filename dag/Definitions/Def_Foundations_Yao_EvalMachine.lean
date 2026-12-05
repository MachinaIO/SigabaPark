import Definitions.Def_Foundations_Yao_EvalLoop

/-! End-to-end evaluator on primitive inputs and its honest Yao law. -/

namespace Foundations.Yao.EvalMachine

open SigabaNeo SigabaNeo.Tape Cslib Turing MultiTapeTM Garbling EvalLoop

abbrev pw (k κ ι : ℕ) := PRF.paramsWord (prfParams k κ ι)

def fieldBound (p : Params) (k κ ι : ℕ) :=
  GarblePack.packBound p κ + (paramsWord p).length + (pw k κ ι).length + κ+1 + ι+3 +
    p.gates*(2*ι+1) + nW p*(2*(κ+1)+1)

noncomputable def machineB (p : Params) (k κ ι B : ℕ) (M : Machine) :=
  (EvalInit.machine (pw k κ ι) ι p.gates B).andThenLin
    ((EvalDriver.machine (κ+1) (nW p) B).andThenLin (loop p k κ ι B M))

noncomputable def machine (p : Params) (k κ ι : ℕ) (M : Machine) :=
  machineB p k κ ι (fieldBound p k κ ι) M

theorem run_machineB {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (B : ℕ) (f : Circuit) (hf : IsCircuit p f) (ts ws : List (List Bool))
    (hb : Bound p k κ ι B (OutputRoute.addresses f.outs)) (hTag : (paramsWord p).length ≤ B)
    (hGF : (garbledF f ts).length ≤ B) (hws : ∀ w ∈ ws, w.length = κ+1)
    (hlen : ws.length = p.inputs+1) (ht : ts.length = f.gates.length) (good : ∀ t ∈ ts, GoodTable (κ+1) t) :
    (machineB p k κ ι B (prf.machine PRF.Alg.eval)).run
      (encodeTuple [paramsWord p,garbledF f ts,encodeTuple ws]) =
      PMF.pure (encodeTuple [evalFn p ι κ F (garbledF f ts) (encodeTuple ws)]) := by
  have hx : (encodeTuple ws).length ≤ B := by
    rw [Glue.length_encodeTuple_eq _ _ hws,hlen]
    exact (Nat.mul_le_mul_right _ (show p.inputs+1 ≤ nW p by unfold nW; omega)).trans hb.bank
  have hsize := hGF
  rw [garbledF,PRFMAC.length_two] at hsize
  have hs : (encCircuit f).length ≤ B := by omega
  change (encodeTuple [encGates f.gates,OutputRoute.addresses f.outs]).length ≤ B at hs
  rw [PRFMAC.length_two] at hs
  have hg : (encGates f.gates).length ≤ B := by omega
  have hT : (encodeTuple ts).length ≤ B := by omega
  have hd := driver_state p k κ ι B 0 [] (encodeTuple ws) _ f.gates ts ws hb (by simp)
    hws (by simpa using hlen) (by simp [hf.1]) ht hg hT (fun g hm => ⟨(hf.2.1 g hm).1.le,(hf.2.1 g hm).2.le⟩)
  have hr := run_loop hc hw B f hf ts ws hb hws hlen ht hg hT good (MLoop.length_le_time_of_mem_run _ _ _
    (by rw [hd]; simp))
  rw [machineB,Machine.run_andThenLin,EvalInit.run_machine _ _ ι p.gates B f ts (encodeTuple ws)
    hb.params hTag hGF hx hb.numbers, PMF.pure_bind,Machine.run_andThenLin,← hf.1,hd,PMF.pure_bind]
  rw [hr]
  simp only [evalFn,garbledF,decodeArgs_encodeTuple' (n := 2) [encCircuit f,encodeTuple ts] rfl,Option.getD_some,List.getD_cons_zero,
    List.getD_cons_succ,decodeBy_apply,decodeArgs_encodeTuple' ts (ht.trans hf.1),
    decodeArgs_encodeTuple' ws hlen]
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil]

theorem honest_good {p : Params} {κ : ℕ} (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (hF : FLen ι κ F) (ρ : Rand p κ) (gs : GateList) (j : ℕ) (hj : j+gs.length ≤ p.gates) :
    ∀ t ∈ tables ι p.inputs (rOf ρ) (fun w u z => F (kOf ρ w u) z) (tokOf (rOf ρ) (kOf ρ))
      (fun _ _ => false) j gs, GoodTable (κ+1) t := by
  induction gs generalizing j with
  | nil => simp [tables]
  | cons g gs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · let r := row ι p.inputs j g (rOf ρ) (fun w u z => F (kOf ρ w u) z)
        (tokOf (rOf ρ) (kOf ρ)) (fun _ _ => false)
      refine ⟨[r false false,r false true,r true false,r true true],rfl,?_,rfl⟩
      have hin (x : ℕ) : rd p.inputs j x < nW p := by
        have h := rd_lt p.inputs j x; unfold nW; omega
      have hout : p.inputs+1+j < nW p := by simp only [List.length_cons] at hj; unfold nW; omega
      have hr (a b : Bool) : (r a b).length = κ+1 := by
        simp [r,row,length_xorW,tokOf,hF _ _ (length_kOf ρ (hin _) _) (length_pt ..),length_kOf ρ hout]
      intro w hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact hr _ _
    · exact ih (j+1) (by simp only [List.length_cons] at hj; omega) _ hm

theorem run_eval {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) (x : List Bool) (hx : IsInput p x) :
    let g := garbleFn p ι F f ρ
    let X := encodeFn p g.2.1 x
    (machine p k κ ι (prf.machine PRF.Alg.eval)).run (encodeTuple [paramsWord p,g.1,X]) =
      PMF.pure (encodeTuple [evalFn p ι κ F g.1 X]) := by
  let ts := GarblePack.honestTables ι F f ρ
  let ws := (List.range (true::x).length).map fun w => tokOf (rOf ρ) (kOf ρ) w ((true::x).getD w true)
  let B := fieldBound p k κ ι
  have hlx : x.length = p.inputs := hx
  have hlen : ws.length = p.inputs+1 := by simp [ws,hlx]
  have hws : ∀ w ∈ ws, w.length = κ+1 := by
    intro w h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    have hwi : i < nW p := by simp only [List.length_cons,hlx] at hi'; unfold nW; omega
    simp [tokOf,length_kOf ρ hwi]
  have ht : ts.length = f.gates.length := length_tables ..
  have htl := Glue.length_encodeTuple_eq ts (4*(2*(κ+1)+1))
    (GarblePack.tableWidths ι F (fLen_of hc hw) ρ f.gates 0 (by simp [hf.1]))
  rw [ht,hf.1] at htl
  have hcir := encCircuit_le f hf
  have hgf : (garbledF f ts).length ≤ GarblePack.packBound p κ := by
    rw [garbledF,PRFMAC.length_two,htl]; dsimp only [GarblePack.packBound]; omega
  have hbase : GarblePack.packBound p κ ≤ B := by dsimp only [B,fieldBound]; omega
  have houts : (OutputRoute.addresses f.outs).length ≤ B := by
    have h := hgf.trans hbase
    rw [garbledF,PRFMAC.length_two] at h
    have he : (encCircuit f).length = 2*(encGates f.gates).length+2*(OutputRoute.addresses f.outs).length+2 :=
      PRFMAC.length_two ..
    omega
  have hb : Bound p k κ ι B (OutputRoute.addresses f.outs) := by
    refine ⟨?_,?_,?_,?_,?_,houts⟩ <;> dsimp only [B,fieldBound,pw] <;> omega
  have h := run_machineB hc hw B f hf ts ws hb (by dsimp only [B,fieldBound];omega) (hgf.trans hbase)
    hws hlen ht (honest_good ι F (fLen_of hc hw) ρ _ 0 (by simp [hf.1]))
  change (machineB p k κ ι B _).run (encodeTuple [paramsWord p,garbledF f ts,
    encodeFn p (encodeTuple ((List.range (p.inputs+1)).map (pairW (tokOf (rOf ρ) (kOf ρ))))) x]) = _
  simpa only [garbleFn,encodeFn_garble p _ x hx,ws,ts,GarblePack.honestTables] using h

theorem deterministic_machine (p : Params) (k κ ι : ℕ) (M : Machine) (hd : M.Deterministic) :
    (machine p k κ ι M).Deterministic := by
  let B := fieldBound p k κ ι
  apply Carry.deterministic_andThenLin _ _ (EvalInit.deterministic_machine _ _ _ _)
  apply Carry.deterministic_andThenLin _ _ (EvalDriver.deterministic_machine _ _ _)
  apply MLoop.deterministic_loopMachine
  · exact Carry.deterministic_andThenLin _ _ (EvalRequest.deterministic_machine _ _)
      (RowMachine.deterministic_machine _ hd _ _ _)
  · exact EvalDriver.deterministic_machine _ _ _
  · exact OutputRoute.deterministic_machine _ _ _

end Foundations.Yao.EvalMachine

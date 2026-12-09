import Definitions.Def_Foundations_Yao_OutputRoute
import Definitions.Def_Foundations_Yao_ImplCore

/-! The final garbler program consumes the original circuit, its serialized tables
and the bank of all wire-label pairs. It emits the three primitive outputs. -/

namespace Foundations.Yao.GarblePack

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM Garbling GGMHM

def inputPairBits (p : Params) (n : ℕ) := (p.inputs+1)*(2*n+1)

def core (p : Params) (n B : ℕ) : Prog 42 :=
  .prim (.copy 15 3) ⨾ rdL 15 12 (B+1) [14,1] ⨾ OutputRoute.rows n (nW p) p.outputs ⨾
  .prim (.copy 15 8) ⨾ mvL 16 15 (inputPairBits p n) ⨾
  frmL 17 B [3,4] ⨾ frmL 41 B [17,16,2]

private theorem lf_rows (n W v : ℕ) : (OutputRoute.rows n W v).LoopFree :=
  (OutputRoute.core_lf n W v).1

private theorem cf_rows (n W v : ℕ) : (OutputRoute.rows n W v).CoinFree := by
  have h := OutputRoute.core_cf n W v
  simpa [OutputRoute.core,Prog.CoinFree,Prog.coinFreeB] using (Bool.and_eq_true_iff.mp h).1

theorem core_lf (p : Params) (n B : ℕ) : (core p n B).LoopFree :=
  ⟨trivial,lf_rdL ..,lf_rows ..,trivial,lf_mvL ..,lf_frmL ..,lf_frmL ..⟩

theorem core_cf (p : Params) (n B : ℕ) : (core p n B).CoinFree := by
  have h := cf_rows n (nW p) p.outputs
  have hr := cf_rdL (15 : Fin 42) 12 (B+1) [14,1]
  have hm := cf_mvL (16 : Fin 42) 15 (inputPairBits p n)
  have hf := cf_frmL (17 : Fin 42) B [3,4]
  have hq := cf_frmL (41 : Fin 42) B [17,16,2]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB,h,hr,hm,hf,hq]

noncomputable def machine (p : Params) (n B : ℕ) :=
  parseM [3,4,8] (core p n B) (B+1) (6*B+3)

theorem take_bank (n m : ℕ) (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = n) :
    (encodeTuple ws).take (m*(2*n+1)) = encodeTuple (ws.take m) := by
  induction m generalizing ws with
  | zero => simp [Prog.encodeTuple_nil]
  | succ m ih =>
    cases ws with
    | nil => simp [Prog.encodeTuple_nil]
    | cons w ws =>
      have hl : (frame w).length = 2*n+1 := by rw [MultiTapeTM.length_frame,hw _ (by simp)]
      have ht := ih ws (fun x hx => hw x (by simp [hx]))
      simp only [Prog.encodeTuple_cons,List.take_succ_cons]
      rw [Nat.succ_mul]
      rw [List.take_append,hl, Nat.add_sub_cancel,ht,List.take_of_length_le (by rw [hl];omega)]

theorem run_machine (p : Params) (n B : ℕ) (f : Circuit) (hf : IsCircuit p f)
    (tabs : List (List Bool)) (ws : List (List Bool)) (hw : ∀ w ∈ ws, w.length = n)
    (hW : ws.length = nW p) (hc : (encCircuit f).length ≤ B)
    (ht : (encodeTuple tabs).length ≤ B) (hb : (encodeTuple ws).length ≤ B)
    (hGF : (garbledF f tabs).length ≤ B) (ho : p.outputs*(2*n+1) ≤ B) :
    (machine p n B).run (encodeTuple [encCircuit f,encodeTuple tabs,encodeTuple ws]) =
      PMF.pure (encodeTuple [garbledF f tabs,encodeTuple (ws.take (p.inputs+1)),
        encodeTuple (f.outs.map fun i => ws.getD i [])]) := by
  let s := ld ([3,4,8] : List (Fin 42)) [encCircuit f,encodeTuple tabs,encodeTuple ws]
  let t := Function.update s (15 : Fin 42) (s 3)
  let u := Function.update (updApp t [14,1] [encGates f.gates,OutputRoute.addresses f.outs]) (15 : Fin 42) []
  let out := encodeTuple (f.outs.map fun i => ws.getD i [])
  let v := Function.update (Function.update u (1 : Fin 42) []) 2 out
  let x := Function.update v (15 : Fin 42) (v 8)
  let inp := encodeTuple (ws.take (p.inputs+1))
  let y := Function.update (Function.update x (16 : Fin 42) (x 16 ++ (x 15).take (inputPairBits p n))) 15
    ((x 15).drop (inputPairBits p n))
  have hne : ws ≠ [] := by intro h; simp [h,nW] at hW; omega
  have hao (o : ℕ) (h : o ∈ f.outs) : o < ws.length := by rw [hW]; exact hf.2.2.2 _ h
  have heq : f.outs.map (WireRoute.atWire ws) = f.outs.map (fun i => ws.getD i []) :=
    List.map_congr_left fun i hi => by simp [WireRoute.atWire,hao i hi]
  have hOut : out.length ≤ B := by
    have hl := Glue.length_encodeTuple_eq (f.outs.map fun i => ws.getD i []) n (by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      rw [List.getD_eq_getElem _ _ (hao i hi)]
      exact hw _ (List.getElem_mem ..))
    simpa only [out,hl,List.length_map,hf.2.2.1] using ho
  have hpfx : inp.length ≤ B := by
    rw [show inp = (encodeTuple ws).take (inputPairBits p n) from (take_bank n (p.inputs+1) ws hw).symm]
    simp only [List.length_take]; exact (min_le_right _ _).trans hb
  have hcir : (encGates f.gates).length ≤ B ∧ (OutputRoute.addresses f.outs).length ≤ B := by
    change (encodeTuple [encGates f.gates,OutputRoute.addresses f.outs]).length ≤ B at hc
    rw [PRFMAC.length_two] at hc; omega
  have hparse : run (rdL 15 12 (B+1) [14,1]) t = u := by
    apply run_rdL (by decide) _ _ _ [] t rfl (by decide) (by decide)
    · intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> omega
    · simp [t,s,ld,updApp]; rfl
    · simp [t,s,ld,updApp]
  have hrows : run (OutputRoute.rows n (nW p) p.outputs) u = v := by
    rw [← hf.2.2.1,OutputRoute.run_rows n (nW p) ws hw hne f.outs u (fun i hi => (hf.2.2.2 i hi).le)
      (by simp [u,t,s,ld,updApp]) (by simp [u,t,s,ld,updApp]) (by simp [u,t,s,ld,updApp])
      (by simp [u,t,s,ld,updApp]) (by simp [u,t,s,ld,updApp]) (by simp [u,t,s,ld,updApp])
      (by simp [u,t,s,ld,updApp]),heq]
    simp [v,u,t,s,ld,updApp,out]
  have h16 : y 16 = inp := by simp [y,x,v,u,t,s,ld,updApp,inp,inputPairBits,take_bank n _ ws hw]
  have h3 : y 3 = encCircuit f := by simp [y,x,v,u,t,s,ld,updApp]
  have h4 : y 4 = encodeTuple tabs := by simp [y,x,v,u,t,s,ld,updApp]
  have h2 : y 2 = out := by simp [y,x,v]
  have h17 : y 17 = [] := by simp [y,x,v,u,t,s,ld,updApp]
  have h41 : y 41 = [] := by simp [y,x,v,u,t,s,ld,updApp]
  let z := Function.update (clrL y [3,4]) (17 : Fin 42) (garbledF f tabs)
  have hfrm : run (frmL 17 B [3,4]) y = z := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> simp [h3,h4,hc,ht])]
    simp [z,h17,h3,h4,garbledF]
  have hlast : run (frmL 41 B [17,16,2]) z 41 = encodeTuple [garbledF f tabs,inp,out] := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [z,clrL,h16,h2,hGF,hpfx,hOut])]
    simp [z,clrL,h41,h16,h2]
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (core_lf ..) (core_cf ..) _ _ _ rfl (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> omega) (by rw [PRFMAC.length_three];omega)]
  change PMF.pure (run (core p n B) s 41) = _
  simp only [core,run_seq,run_prim,Prim.apply]
  change PMF.pure (run (frmL 41 B [17,16,2]) (run (frmL 17 B [3,4])
    (run (mvL 16 15 (inputPairBits p n)) (Function.update (run (OutputRoute.rows n (nW p) p.outputs)
    (run (rdL 15 12 (B+1) [14,1]) t)) 15 ((run (OutputRoute.rows n (nW p) p.outputs)
    (run (rdL 15 12 (B+1) [14,1]) t)) 8)))) 41) = _
  rw [hparse,hrows,run_mvL (by decide)]
  exact congrArg PMF.pure (by change run (frmL 41 B [17,16,2]) (run (frmL 17 B [3,4]) y) 41 = _; rw [hfrm,hlast])

/-- Sufficient common field bound for all honest inputs to the serializer. -/
def packBound (p : Params) (κ : ℕ) :=
  let n := Select.pairLen (κ+1)
  let tw := 4*(2*(κ+1)+1)
  2*circuitBound p + 2*(p.gates*(2*tw+1)) + 2 + nW p*(2*n+1) + p.outputs*(2*n+1)

def pairBank {p : Params} {κ : ℕ} (ρ : Rand p κ) :=
  (List.range (nW p)).map (pairW (tokOf (rOf ρ) (kOf ρ)))

theorem bankWidths {p : Params} {κ : ℕ} (ρ : Rand p κ) :
    ∀ v ∈ pairBank ρ, v.length = Select.pairLen (κ+1) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  apply Select.pair_length (u := Select.wirePair ρ i)
  exact Select.good_wires ρ (List.range (nW p)) (fun _ h => List.mem_range.mp h) _
    (List.mem_map.mpr ⟨i,hi,rfl⟩)

def honestTables {p : Params} {κ : ℕ} (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (ρ : Rand p κ) :=
  tables ι p.inputs (rOf ρ) (fun w u z => F (kOf ρ w u) z) (tokOf (rOf ρ) (kOf ρ))
    (fun _ _ => false) 0 f.gates

theorem tableWidths {p : Params} {κ : ℕ} (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (hF : FLen ι κ F) (ρ : Rand p κ) (gs : GateList) (j : ℕ) (hj : j+gs.length ≤ p.gates) :
    ∀ t ∈ tables ι p.inputs (rOf ρ) (fun w u z => F (kOf ρ w u) z) (tokOf (rOf ρ) (kOf ρ))
      (fun _ _ => false) j gs, t.length = 4*(2*(κ+1)+1) := by
  induction gs generalizing j with
  | nil => simp [tables]
  | cons g gs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · apply Glue.length_encodeTuple_eq
      intro y hy
      have hin (x : ℕ) : rd p.inputs j x < nW p := by
        have h := rd_lt p.inputs j x; unfold nW; omega
      have hout : p.inputs+1+j < nW p := by simp only [List.length_cons] at hj; unfold nW; omega
      have hr (a b : Bool) : (row ι p.inputs j g (rOf ρ) (fun w u z => F (kOf ρ w u) z)
          (tokOf (rOf ρ) (kOf ρ)) (fun _ _ => false) a b).length = κ+1 := by
        simp [row,length_xorW,tokOf,hF _ _ (length_kOf ρ (hin _) _) (length_pt ..),
          length_kOf ρ hout]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact hr _ _
    · apply ih (j+1) (by simp only [List.length_cons] at hj; omega) _ hm

theorem run_garbleFn {p : Params} {κ : ℕ} (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (hF : FLen ι κ F) (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) :
    (machine p (Select.pairLen (κ+1)) (packBound p κ)).run
      (encodeTuple [encCircuit f,encodeTuple (honestTables ι F f ρ),encodeTuple (pairBank ρ)]) =
      PMF.pure (packGarble (garbleFn p ι F f ρ)) := by
  let ws := pairBank ρ
  let tabs := honestTables ι F f ρ
  have hW : ws.length = nW p := by simp [ws,pairBank]
  have hc := encCircuit_le f hf
  have ht := Glue.length_encodeTuple_eq tabs (4*(2*(κ+1)+1))
    (tableWidths ι F hF ρ f.gates 0 (by simp [hf.1]))
  have htlen : tabs.length = p.gates := (length_tables ..).trans hf.1
  rw [htlen] at ht
  have hb := Glue.length_encodeTuple_eq ws _ (bankWidths ρ)
  rw [hW] at hb
  have hgf : (garbledF f tabs).length = 2*(encCircuit f).length + 2*(encodeTuple tabs).length+2 :=
    PRFMAC.length_two ..
  rw [run_machine p _ _ f hf tabs ws (bankWidths ρ) hW (by dsimp only [packBound]; omega)
    (by dsimp only [packBound]; omega) (by dsimp only [packBound]; omega) (by dsimp only [packBound]; omega)
    (by dsimp only [packBound]; omega)]
  have hi : p.inputs+1 ≤ nW p := by unfold nW; omega
  have hget : f.outs.map (fun i => ws.getD i []) = f.outs.map (pairW (tokOf (rOf ρ) (kOf ρ))) := by
    apply List.map_congr_left
    intro i hm
    have h := hf.2.2.2 i hm
    change i < nW p at h
    rw [List.getD_eq_getElem _ _ (hW ▸ h)]
    simp [ws,pairBank,h]
  rw [hget]
  simp only [packGarble,garbleFn,ws,pairBank,← List.map_take,List.take_range, Nat.min_eq_left hi,tabs,honestTables]

theorem count_core (p : Params) (n B : ℕ) : pcount (core p n B) =
    1 + (2*(8*(B+1)+2)+1) +
    (p.outputs*(8*(nW p+1)+2 + (nW p*(2*n+5)+3*n+8) + (5*n+2) + 1)+1) +
    1 + (2*inputPairBits p n+1) + (2*(5*B+2)+1) + (3*(5*B+2)+1) := by
  simp only [core,OutputRoute.rows,OutputRoute.one,pcount,pcount_rdL,pcount_rep,
    pcount_rdN,WireRoute.count_wire,pcount_frmN,pcount_mvL,pcount_frmL,List.length_cons,List.length_nil]
  ring

theorem cost_machine (p : Params) (n B : ℕ) : (machine p n B).cost ≤
    KM*(6*B+3+3*(8*(B+1)+2)+pcount (core p n B)+2)^2 :=
  cost_parseM_le [3,4,8] (core_lf ..) _ _

end Foundations.Yao.GarblePack

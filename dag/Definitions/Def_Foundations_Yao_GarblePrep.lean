import Definitions.Def_Foundations_Yao_GarblePlan

/-! Prepare the complete queue of physical rows from the circuit and its
wire-pair bank. The PRF machine itself is shared by the subsequent loop. -/

namespace Foundations.Yao.GarblePrep

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM Garbling GarblePlan

def jobs {p : Params} {κ : ℕ} (pw : List Bool) (ι : ℕ) (ρ : Rand p κ) :
    ℕ → GateList → List (List Bool)
  | _,[] => []
  | j,g::gs => group pw ι j ρ g ++ jobs pw ι ρ (j+1) gs

theorem length_jobs {p : Params} {κ : ℕ} (pw : List Bool) (ι : ℕ) (ρ : Rand p κ) (gs : GateList) (j : ℕ) :
    (jobs pw ι ρ j gs).length = 4*gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [jobs,group,ih]; omega

theorem enc_append (xs ys : List (List Bool)) :
    encodeTuple (xs++ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [Prog.encodeTuple_nil]
  | cons a xs ih => simp [Prog.encodeTuple_cons,ih,List.append_assoc]

def gates (p : Params) (κ ι B : ℕ) : ℕ → ℕ → Prog 42
  | _,0 => Prog.nop 28
  | j,m+1 => one p κ ι B j ⨾ gates p κ ι B (j+1) m

theorem run_gates {p : Params} {κ : ℕ} (ι B j : ℕ) (ρ : Rand p κ) (gs : GateList)
    (pw acc circuit : List Bool) (hj : j+gs.length ≤ p.gates) (hg : ∀ g ∈ gs, g.1 ≤ nW p ∧ g.2 ≤ nW p)
    (hp : pw.length ≤ B) (hi : ι+3 ≤ B) (hn : κ+1 ≤ B) :
    let bank := encodeTuple (GarblePack.pairBank ρ)
    run (gates p κ ι B j gs.length) (st gs pw acc circuit bank) =
      st [] pw (acc ++ encodeTuple (jobs pw ι ρ j gs)) circuit bank := by
  induction gs generalizing j acc with
  | nil => simp [gates,run_nop,jobs,Prog.encodeTuple_nil]
  | cons g gs ih =>
    simp only [List.length_cons] at hj ⊢
    rw [gates,run_seq,run_one ι B j ρ g gs pw acc circuit (by omega) (hg _ (by simp)) hp hi hn]
    rw [ih (j+1) _ (by omega) (fun g h => hg g (by simp [h]))]
    simp [jobs,enc_append,List.append_assoc]

def core (p : Params) (κ ι B : ℕ) (pw : List Bool) : Prog 42 :=
  .prim (.copy 15 36) ⨾ rdN 1 15 12 (B+1) ⨾ .prim (.clear 15) ⨾ NumberKit.emitW 19 pw ⨾
    gates p κ ι B 0 p.gates ⨾ frmL 28 B [36,29] ⨾ .prim (.copy 41 28)

theorem one_lf (p : Params) (κ ι B j : ℕ) : (one p κ ι B j).LoopFree :=
  ⟨⟨trivial,lf_mvL ..⟩,GateRoute.lf_gate ..,DHM.lf_unframeN ..,lf_rdL ..,lf_rdL ..,lf_rdL ..,
    DHM.lf_emitW ..,GarbleJob.lf_queue ..,EtMR.lf_clrs _⟩

theorem one_cf (p : Params) (κ ι B j : ℕ) : (one p κ ι B j).CoinFree := by
  have a := cf_mvL (8 : Fin 42) 26 (before p κ j)
  have g := GateRoute.cf_gate (pairBits κ) (nW p)
  have u := DHM.cf_unframeN (5 : Fin 42) 26 (pairBits κ)
  have ha := cf_rdL (3 : Fin 42) 12 (κ+2) [30,31]
  have hb := cf_rdL (4 : Fin 42) 12 (κ+2) [32,33]
  have hc := cf_rdL (5 : Fin 42) 12 (κ+2) [34,35]
  have e := NumberKit.coinFree_emitW (18 : Fin 42) (natBits ι j)
  have q := GarbleJob.cf_queue B
  have r : (EtMR.keepP keep).CoinFree := EtMR.cf_clrs _
  simp only [Prog.CoinFree] at *
  simp [one,splitP,Prog.coinFreeB,a,g,u,ha,hb,hc,e,q,r]

theorem gates_lf (p : Params) (κ ι B m j : ℕ) : (gates p κ ι B j m).LoopFree := by
  induction m generalizing j with
  | zero => trivial
  | succ m ih => exact ⟨one_lf ..,ih _⟩

theorem gates_cf (p : Params) (κ ι B m j : ℕ) : (gates p κ ι B j m).CoinFree := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have h := one_cf p κ ι B j
    have h' := ih (j+1)
    simp only [Prog.CoinFree] at *
    simp [gates,Prog.coinFreeB,h,h']

theorem core_lf (p : Params) (κ ι B : ℕ) (pw : List Bool) : (core p κ ι B pw).LoopFree :=
  ⟨trivial,lf_rdN ..,trivial,DHM.lf_emitW ..,gates_lf ..,lf_frmL ..,trivial⟩

theorem core_cf (p : Params) (κ ι B : ℕ) (pw : List Bool) : (core p κ ι B pw).CoinFree := by
  have h := cf_rdN (1 : Fin 42) 15 12 (B+1)
  have e := NumberKit.coinFree_emitW (19 : Fin 42) pw
  have g := gates_cf p κ ι B p.gates 0
  have f := cf_frmL (28 : Fin 42) B [36,29]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB,h,e,g,f]

noncomputable def machine (p : Params) (κ ι B : ℕ) (pw : List Bool) :=
  parseM [36,29] (core p κ ι B pw) (B+1) (4*B+2)

theorem run_machine {p : Params} {κ : ℕ} (ι B : ℕ) (pw : List Bool) (f : Circuit)
    (hf : IsCircuit p f) (ρ : Rand p κ) (hp : pw.length ≤ B) (hi : ι+3 ≤ B) (hn : κ+1 ≤ B)
    (hc : (encCircuit f).length ≤ B) (hb : (encodeTuple (GarblePack.pairBank ρ)).length ≤ B) :
    let bank := encodeTuple (GarblePack.pairBank ρ)
    (machine p κ ι B pw).run (encodeTuple [encCircuit f,bank]) =
      PMF.pure (encodeTuple (jobs pw ι ρ 0 f.gates) ++ encodeTuple [encCircuit f,bank]) := by
  intro bank
  let s := ld ([36,29] : List (Fin 42)) [encCircuit f,bank]
  let t := Function.update s (15 : Fin 42) (s 36)
  let u := Function.update (Function.update t (1 : Fin 42) (t 1 ++ encGates f.gates))
    15 (frame (OutputRoute.addresses f.outs))
  let v := Function.update u (15 : Fin 42) []
  have hg : (encGates f.gates).length < B+1 := by
    change (encodeTuple [encGates f.gates,OutputRoute.addresses f.outs]).length ≤ B at hc
    rw [PRFMAC.length_two] at hc;omega
  have hr : run (rdN 1 15 12 (B+1)) t = u := by
    apply run_rdN (by decide) (by decide) (by decide) _ _ _ t _ _ hg
    · simp [t,s,ld,updApp,encCircuit,OutputRoute.addresses,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
    · simp [t,s,ld,updApp]
  have he : run (NumberKit.emitW 19 pw) v = st f.gates pw [] (encCircuit f) bank := by
    rw [NumberKit.run_emitW]
    funext q
    by_cases h : q ∈ keep
    · simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [st,keep,v,u,t,s,ld,updApp]
    · simp only [keep,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      obtain ⟨a,b,c,d,e⟩ := h
      by_cases h15 : q = 15
      · subst q; simp [v,st,keep,ld,updApp]
      · simp [v,u,t,s,st,keep,ld,updApp,a,b,c,d,e,h15]
  have hgate := run_gates ι B 0 ρ f.gates pw [] (encCircuit f) (by simp [hf.1])
    (fun g h => ⟨(hf.2.1 g h).1.le,(hf.2.1 g h).2.le⟩) hp hi hn
  rw [hf.1] at hgate
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (core_lf ..) (core_cf ..) _ _ _ rfl (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · omega
    · exact Nat.lt_succ_of_le hb) (by
    rw [PRFMAC.length_two];dsimp only [bank];omega)]
  change PMF.pure (run (core p κ ι B pw) s 41) = _
  rw [core,run_seq,run_prim,show Prim.apply (.copy 15 36) s = t from rfl,run_seq,hr,run_seq,run_prim,
    show Prim.apply (.clear 15) u = v from rfl,run_seq,he,run_seq,hgate,run_seq,
    run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> simp [st,keep,ld,updApp,hc,hb]),run_prim]
  simp [Prim.apply,st,keep,ld,updApp,bank]

def gateCount (p : Params) (κ ι B : ℕ) :=
  1 + (2*(nW p*(2*pairBits κ+1))+1) + pcount (GateRoute.gate (pairBits κ) (nW p)) +
  (3*pairBits κ+1) + 3*(2*(8*(κ+2)+2)+1) + (ι+1) + pcount (GarbleJob.queue B) + pcount (EtMR.keepP keep)

theorem count_one (p : Params) (κ ι B j : ℕ) (hj : j ≤ p.gates) :
    pcount (one p κ ι B j) ≤ gateCount p κ ι B := by
  have h := Nat.mul_le_mul_right (2*pairBits κ+1) (show p.inputs+1+j ≤ nW p by unfold nW;omega)
  simp only [one,splitP,pcount,pcount_mvL,DHM.pcount_unframeN,pcount_rdL,DHM.pcount_emitW,
    length_natBits,List.length_cons,List.length_nil,before,gateCount]
  omega

theorem count_gates (p : Params) (κ ι B j m : ℕ) (hj : j+m ≤ p.gates) :
    pcount (gates p κ ι B j m) ≤ m*gateCount p κ ι B+1 := by
  induction m generalizing j with
  | zero => simp [gates,Prog.nop,pcount]
  | succ m ih =>
    apply (Nat.add_le_add (count_one p κ ι B j (by omega)) (ih (j+1) (by omega))).trans
    rw [Nat.succ_mul];omega

theorem cost_machine (p : Params) (κ ι B : ℕ) (pw : List Bool) :
    (machine p κ ι B pw).cost ≤ KM*(4*B+2+2*(8*(B+1)+2)+
      (1+(8*(B+1)+2)+1+(pw.length+1)+(p.gates*gateCount p κ ι B+1)+(2*(5*B+2)+1)+1)+2)^2 := by
  apply (cost_parseM_le [36,29] (core_lf ..) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := count_gates p κ ι B 0 p.gates (by simp)
  simp only [core,pcount,pcount_rdN,DHM.pcount_emitW,pcount_frmL,List.length_cons,List.length_nil]
  omega

end Foundations.Yao.GarblePrep

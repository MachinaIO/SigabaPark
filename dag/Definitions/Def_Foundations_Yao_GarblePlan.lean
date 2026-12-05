import Definitions.Def_Foundations_Yao_GarbleJob
import Definitions.Def_Foundations_Yao_GarbleBank
import Definitions.Def_Foundations_EtM_CPARed

/-! Compile one gate of the garbler's request preparation from the original
circuit codec and the full wire-pair bank. The known gate position determines
the length of the initialized wire prefix, including the wire-zero fallback. -/

namespace Foundations.Yao.GarblePlan

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM Garbling

def keep : List (Fin 42) := [1,19,28,36,29]
def st (gs : GateList) (pw acc circuit bank : List Bool) : Store 42 :=
  ld keep [encGates gs,pw,acc,circuit,bank]

def pairBits (κ : ℕ) := Select.pairLen (κ+1)

def before (p : Params) (κ j : ℕ) := (p.inputs+1+j)*(2*pairBits κ+1)

def splitP (p : Params) (κ j : ℕ) : Prog 42 :=
  .prim (.copy 26 29) ⨾ mvL 8 26 (before p κ j)

def one (p : Params) (κ ι B j : ℕ) : Prog 42 :=
  splitP p κ j ⨾ GateRoute.gate (pairBits κ) (nW p) ⨾ DHM.unframeN 5 26 (pairBits κ) ⨾
  rdL 3 12 (κ+2) [30,31] ⨾ rdL 4 12 (κ+2) [32,33] ⨾ rdL 5 12 (κ+2) [34,35] ⨾
  NumberKit.emitW 18 (natBits ι j) ⨾ GarbleJob.queue B ⨾ EtMR.keepP keep

def active {p : Params} {κ : ℕ} (ρ : Rand p κ) (w : ℕ) (a : Bool) :=
  tokOf (rOf ρ) (kOf ρ) w (xor a (rOf ρ w))

def rowJob {p : Params} {κ : ℕ} (pw : List Bool) (ι j : ℕ) (ρ : Rand p κ) (g : ℕ × ℕ) (a b : Bool) :=
  let A := rd p.inputs j g.1
  let D := rd p.inputs j g.2
  let C := p.inputs+1+j
  let u := xor a (rOf ρ A)
  let v := xor b (rOf ρ D)
  GarbleJob.req pw (natBits ι j) (active ρ A a) (active ρ D b)
    (tokOf (rOf ρ) (kOf ρ) C (!(u && v)))

def group {p : Params} {κ : ℕ} (pw : List Bool) (ι j : ℕ) (ρ : Rand p κ) (g : ℕ × ℕ) :=
  [rowJob pw ι j ρ g false false,rowJob pw ι j ρ g false true,
   rowJob pw ι j ρ g true false,rowJob pw ι j ρ g true true]

private theorem enc_append (xs ys : List (List Bool)) :
    encodeTuple (xs++ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [Prog.encodeTuple_nil]
  | cons w ws ih => simp [Prog.encodeTuple_cons,ih,List.append_assoc]

theorem split_bank {p : Params} {κ : ℕ} (ρ : Rand p κ) (j : ℕ) (hj : j < p.gates) :
    let C := p.inputs+1+j
    let P := pairW (tokOf (rOf ρ) (kOf ρ))
    let bank := encodeTuple (GarblePack.pairBank ρ)
    bank.take (before p κ j) = encodeTuple ((List.range C).map P) ∧
    ∃ rest, bank.drop (before p κ j) = frame (P C) ++ rest := by
  intro C P bank
  have hC : C < nW p := by dsimp [C,nW];omega
  have hg := GarblePack.bankWidths ρ
  have htake := GarblePack.take_bank (pairBits κ) C (GarblePack.pairBank ρ) hg
  have hdrop := WireRoute.drop_bank (pairBits κ) C (GarblePack.pairBank ρ) hg
  constructor
  · change (encodeTuple (GarblePack.pairBank ρ)).take (C*(2*pairBits κ+1)) = _
    dsimp only [P]
    simpa only [GarblePack.pairBank,← List.map_take,List.take_range,Nat.min_eq_left hC.le] using htake
  · have hi : C < (GarblePack.pairBank ρ).length := by simpa [GarblePack.pairBank] using hC
    have hd := (List.getElem_cons_drop hi).symm
    refine ⟨encodeTuple ((GarblePack.pairBank ρ).drop (C+1)),?_⟩
    rw [show bank.drop (before p κ j) = encodeTuple ((GarblePack.pairBank ρ).drop C) from hdrop,hd,Prog.encodeTuple_cons]
    simp [GarblePack.pairBank,P]

theorem run_one {p : Params} {κ : ℕ} (ι B j : ℕ) (ρ : Rand p κ) (g : ℕ × ℕ) (gs : GateList)
    (pw acc circuit : List Bool) (hj : j < p.gates) (hg : g.1 ≤ nW p ∧ g.2 ≤ nW p)
    (hp : pw.length ≤ B) (hi : ι+3 ≤ B) (hn : κ+1 ≤ B) :
    let bank := encodeTuple (GarblePack.pairBank ρ)
    run (one p κ ι B j) (st (g::gs) pw acc circuit bank) =
      st gs pw (acc ++ encodeTuple (group pw ι j ρ g)) circuit bank := by
  intro bank
  let C := p.inputs+1+j
  let A := rd p.inputs j g.1
  let D := rd p.inputs j g.2
  let T := tokOf (rOf ρ) (kOf ρ)
  let P := pairW T
  let past := (List.range C).map P
  let s := st (g::gs) pw acc circuit bank
  obtain ⟨ht,rest,hr⟩ := split_bank ρ j hj
  let s1 := Function.update (Function.update s (8 : Fin 42) (encodeTuple past)) 26 (frame (P C) ++ rest)
  let s2 := Function.update (Function.update (Function.update s1 (1 : Fin 42) (encGates gs)) 3 (P A)) 4 (P D)
  let s3 := Function.update (Function.update s2 (5 : Fin 42) (P C)) 26 rest
  let s4 := Function.update (updApp s3 [30,31] [T A false,T A true]) (3 : Fin 42) []
  let s5 := Function.update (updApp s4 [32,33] [T D false,T D true]) (4 : Fin 42) []
  let s6 := Function.update (updApp s5 [34,35] [T C false,T C true]) (5 : Fin 42) []
  let s7 := Function.update s6 (18 : Fin 42) (natBits ι j)
  have hC : C < nW p := by dsimp [C,nW];omega
  have hA : A < C := rd_lt .. 
  have hD : D < C := rd_lt ..
  have htok (w : ℕ) (hw : w < nW p) (u : Bool) : (T w u).length = κ+1 := by
    simp [T,tokOf,length_kOf ρ hw]
  have hpair (w : ℕ) (hw : w < nW p) : (P w).length = pairBits κ := by
    simp only [P,pairW,PRFMAC.length_two,htok w hw,pairBits,Select.pairLen]
  have hs : run (splitP p κ j) s = s1 := by
    rw [splitP,run_seq,run_prim,run_mvL (by decide)]
    funext q
    by_cases a : q = 26 <;> by_cases b : q = 8 <;> simp [s1,s,st,keep,ld,updApp,Prim.apply,bank,ht,hr,past,C,P,T,a,b]
  have hread (w : ℕ) (hw : w < C) : past.getD w [] = P w := by
    rw [List.getD_eq_getElem _ _ (by simpa [past] using hw)];simp [past]
  have hgate : run (GateRoute.gate (pairBits κ) (nW p)) s1 = s2 := by
    have h := GateRoute.run_gate (pairBits κ) (nW p) p.inputs j g gs past s1 hg.1 hg.2 (by
      intro v hv; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact hpair w ((List.mem_range.mp hw).trans hC)) (by simp [past,C])
      (by simp [s1]) (by simp [s1,s,st,keep,ld,updApp]) (by simp [s1,s,st,keep,ld,updApp])
      (by simp [s1,s,st,keep,ld,updApp]) (by simp [s1,s,st,keep,ld,updApp]) (by simp [s1,s,st,keep,ld,updApp])
      (by simp [s1,s,st,keep,ld,updApp]) (by simp [s1,s,st,keep,ld,updApp])
    rw [h]
    rw [hread (rd p.inputs j g.1) hA,hread (rd p.inputs j g.2) hD]
  have hnext : run (DHM.unframeN 5 26 (pairBits κ)) s2 = s3 := by
    rw [← hpair C hC, DHM.run_unframeN (by decide) (P C) rest _ (by simp [s2,s1])]
    simp [s3,s2,s1,s,st,keep,ld,updApp]
  have hdecode {i : Fin 42} (tapes : List (Fin 42)) (w : ℕ) (hwi : w < nW p) (t : Store 42)
      (hi' : i ≠ 12) (hlen : tapes.length = 2) (hn' : i ∉ tapes) (hn'' : 12 ∉ tapes)
      (hval : t i = P w) (hscr : t 12 = []) :
      run (rdL i 12 (κ+2) tapes) t = Function.update (updApp t tapes [T w false,T w true]) i [] := by
    apply run_rdL hi' _ _ _ [] t hlen hn' hn''
    · intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> rw [htok w hwi] <;> omega
    · simpa [P,pairW] using hval
    · exact hscr
  have h4 : run (rdL 3 12 (κ+2) [30,31]) s3 = s4 := hdecode _ A (hA.trans hC) s3 (by decide) rfl (by decide)
    (by decide) (by simp [s3,s2]) (by simp [s3,s2,s1,s,st,keep,ld,updApp])
  have h5 : run (rdL 4 12 (κ+2) [32,33]) s4 = s5 := hdecode _ D (hD.trans hC) s4 (by decide) rfl (by decide)
    (by decide) (by simp [s4,s3,s2,updApp]) (by simp [s4,s3,s2,s1,s,st,keep,ld,updApp])
  have h6 : run (rdL 5 12 (κ+2) [34,35]) s5 = s6 := hdecode _ C hC s5 (by decide) rfl (by decide)
    (by decide) (by simp [s5,s4,s3,updApp]) (by simp [s5,s4,s3,s2,s1,s,st,keep,ld,updApp])
  have h7 : run (NumberKit.emitW 18 (natBits ι j)) s6 = s7 := by
    rw [NumberKit.run_emitW];simp [s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
  have hAv (u : Bool) : s7 (GarbleJob.aTape u) = T A u := by
    cases u <;> simp [GarbleJob.aTape,s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
  have hDv (u : Bool) : s7 (GarbleJob.bTape u) = T D u := by
    cases u <;> simp [GarbleJob.bTape,s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
  have hCv (u : Bool) : s7 (GarbleJob.cTape u) = T C u := by
    cases u <;> simp [GarbleJob.cTape,s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
  have h19 : s7 19 = pw := by simp [s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
  have h18 : s7 18 = natBits ι j := by simp [s7]
  have hgood : GarbleJob.Valid B s7 := by
    constructor
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
    · intro u; rw [hAv]; exact ⟨_,_,rfl,(length_kOf ρ (hA.trans hC) u).le.trans (by omega)⟩
    · intro u; rw [hDv]; exact ⟨_,_,rfl,(length_kOf ρ (hD.trans hC) u).le.trans (by omega)⟩
    · intro u; rw [hCv,htok C hC];exact hn
    · simpa [h19] using hp
    · simpa [h18,length_natBits] using hi
  have hzeroA : (s7 30).headD false = rOf ρ A := by
    rw [show (30 : Fin 42) = GarbleJob.aTape false from rfl,hAv];simp [T,tokOf]
  have hzeroD : (s7 32).headD false = rOf ρ D := by
    rw [show (32 : Fin 42) = GarbleJob.bTape false from rfl,hDv];simp [T,tokOf]
  have he (a b : Bool) : GarbleJob.job s7 a b = rowJob pw ι j ρ g a b := by
    simp only [GarbleJob.job,hzeroA,hzeroD,hAv,hDv,hCv,h18,h19];rfl
  have hJobs : GarbleJob.jobs s7 = group pw ι j ρ g := by simp [GarbleJob.jobs,group,he]
  rw [one,run_seq,hs,run_seq,hgate,run_seq,hnext,run_seq,h4,run_seq,h5,run_seq,h6,run_seq,h7,run_seq,
    GarbleJob.run_queue B s7 hgood,hJobs]
  funext q
  rw [EtMR.run_keepP]
  by_cases hq : q ∈ keep
  · rw [if_pos hq]
    simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [s7,s6,s5,s4,s3,s2,s1,s,st,keep,ld,updApp]
  · simp only [keep,List.mem_cons,List.not_mem_nil,or_false,not_or] at hq
    obtain ⟨a,b,c,d,e⟩ := hq
    simp [st,keep,ld,updApp,a,b,c,d,e]

end Foundations.Yao.GarblePlan

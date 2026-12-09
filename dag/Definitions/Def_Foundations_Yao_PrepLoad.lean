import Definitions.Def_Foundations_Yao_ClearMachine
import Definitions.Def_Foundations_Yao_KernelGuard

/-! Load a successful challenge, select its challenge input, and compute the clear
wire values while retaining the circuit, cached replies, and complete seed. -/
namespace Foundations.Yao.PrepLoad
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM GGMHM

theorem canonical {p : Params} {b : Bool} {q x : List Bool} {f : Circuit}
    (h : OneShotParse.parse p b q = some (f,x)) :
    ∃ a d, q = encodeTuple [encCircuit f,a,d] ∧ x = (if b then d else a) := by
  obtain ⟨g,a,d,hg,ha,hd,rfl⟩ := (QueryGuardMachine.parse_iff p b q).mp (by simp [h])
  have hc := (OneShotParse.shape_iff p g).mpr hg
  change a.length = p.inputs at ha
  change d.length = p.inputs at hd
  simp [OneShotParse.parse,OneShotParse.args_eq,decodeArgs_encodeTuple' (n := 3) [_,_,_] rfl,
    OneShotParse.circuit_enc,hc,ha,hd] at h
  exact ⟨a,d,by rw [← h.1],h.2.symm⟩

def chooseReg (b : Bool) : Fin 42 := if b then 6 else 5
def core (b : Bool) (N : ℕ) : Prog 42 :=
  rdL 1 12 (N+1) [4,5,6] ⨾ .prim (.tail 2) ⨾ .prim (.copy 7 4) ⨾
    frmL 9 N [7,chooseReg b] ⨾ frmL 41 (4*N+2) [9,4,2,3]
noncomputable def start (b : Bool) (N : ℕ) := parseM [1,2,3] (core b N) (N+1) N

theorem cert (b : Bool) (N : ℕ) : (core b N).LoopFree ∧ (core b N).CoinFree := by
  have hr := cf_rdL (1 : Fin 42) 12 (N+1) [4,5,6]
  have hf := cf_frmL (9 : Fin 42) N [7,chooseReg b]
  have hg := cf_frmL (41 : Fin 42) (4*N+2) [9,4,2,3]
  exact ⟨⟨lf_rdL ..,trivial,trivial,lf_frmL ..,lf_frmL ..⟩,by simp_all [core,Prog.CoinFree,coinFreeB]⟩

theorem run_start (b : Bool) (N : ℕ) (c a d bank seed : List Bool)
    (hn : (KernelGuard.orig (encodeTuple [c,a,d]) false bank seed).length ≤ N) :
    let x := if b then d else a
    (start b N).run (KernelGuard.orig (encodeTuple [c,a,d]) false bank seed) =
      PMF.pure (encodeTuple [encodeTuple [c,x],c,bank,seed]) := by
  intro x
  let q := encodeTuple [c,a,d]
  have hz := hn
  simp only [KernelGuard.orig,PRFMAC.length_three,List.length_cons] at hz
  let s : Store 42 := ld [1,2,3] [q,false::bank,seed]
  let t := Function.update (updApp s [4,5,6] [c,a,d]) (1 : Fin 42) []
  let u := Function.update (Function.update t (2 : Fin 42) bank) 7 c
  have hr : run (rdL 1 12 (N+1) [4,5,6]) s = t := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw;rcases hw with rfl|rfl|rfl <;> omega
    · simp [s,q,ld,updApp]
    · simp [s,ld,updApp]
  have hu : Prim.apply (.copy 7 4) (Prim.apply (.tail 2) t) = u := by simp [Prim.apply,u,t,s,updApp,ld]
  let v := Function.update (clrL u [7,chooseReg b]) (9 : Fin 42) (encodeTuple [c,x])
  have hf : run (frmL 9 N [7,chooseReg b]) u = v := by
    cases b <;> rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [chooseReg,u,t,s,updApp,ld] <;> omega)] <;>
      simp [v,u,t,s,x,chooseReg,updApp,ld]
  have hxx : x.length ≤ N := by cases b <;> simp [x] <;> omega
  have hw : (encodeTuple [c,x]).length ≤ 4*N+2 := by rw [PRFMAC.length_two];omega
  rw [KernelGuard.orig,start,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro w h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> (try simp only [PRFMAC.length_three,List.length_cons]) <;> omega) hn]
  change PMF.pure (run (core b N) s 41) = _
  rw [core,run_seq,hr,run_seq,run_prim,run_seq,run_prim,hu,run_seq,hf,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> cases b <;> simp [v,u,t,s,chooseReg,clrL,updApp,ld,hw] <;> omega)]
  cases b <;> simp [v,u,t,s,chooseReg,clrL,updApp,ld]

noncomputable def machine (p : Params) (b : Bool) (N : ℕ) :=
  (start b N).andThenLin (Carry.onFirst (ClearMachine.machine p) (16*N+20))

theorem run_machine {p : Params} {b : Bool} {q x : List Bool} {f : Circuit}
    (hp : OneShotParse.parse p b q = some (f,x)) (bank seed : List Bool) (N : ℕ)
    (hn : (KernelGuard.orig q false bank seed).length ≤ N) :
    (machine p b N).run (KernelGuard.orig q false bank seed) =
      PMF.pure (encodeTuple [ClearWires.bank (f.wires x),encCircuit f,bank,seed]) := by
  obtain ⟨hf,hx⟩ := OneShotParse.parse_valid hp
  obtain ⟨a,d,rfl,he⟩ := canonical hp
  rw [machine,Machine.run_andThenLin,run_start _ _ _ _ _ _ _ hn,PMF.pure_bind,← he]
  change (Carry.onFirst _ _).run (Turing.MultiTapeTM.frame (encodeTuple [encCircuit f,x]) ++
    encodeTuple [encCircuit f,bank,seed]) = _
  rw [Carry.run_onFirst,ClearMachine.run_machine p f x hf hx,PMF.pure_map]
  · rfl
  · simp only [KernelGuard.orig,PRFMAC.length_three,List.length_cons] at hn
    simp only [List.length_append,Turing.MultiTapeTM.length_frame,PRFMAC.length_two,PRFMAC.length_three]
    cases b <;> simp_all <;> omega

theorem cost_start (b : Bool) (N : ℕ) : (start b N).cost ≤ KM*(N+3*(8*(N+1)+2)+
    (3*(8*(N+1)+2)+1+2+(2*(5*N+2)+1)+(4*(5*(4*N+2)+2)+1))+2)^2 := by
  apply (cost_parseM_le _ (cert ..).1 ..).trans
  apply le_of_eq
  simp only [core,pcount,pcount_rdL,pcount_frmL,List.length_cons,List.length_nil];ring

end Foundations.Yao.PrepLoad

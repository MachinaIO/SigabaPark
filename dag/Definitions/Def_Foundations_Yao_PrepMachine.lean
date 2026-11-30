import Definitions.Def_Foundations_Yao_PrepGates
import Definitions.Def_Foundations_Yao_PrepTail
import Definitions.Def_Foundations_Yao_HybridReduction

/-! The successful-query queue preparer for the one-shot Yao PRF reduction. -/
namespace Foundations.Yao.PrepMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM GGMHM PrepWriter PrepGates

def load (B : ℕ) : Prog 42 := .prim (.copy 27 36) ⨾ rdL 27 12 (B+1) [1,11] ⨾ EtMR.keepP keep

theorem run_load (B : ℕ) (f : Circuit) (bank rs : Word) (hc : (encCircuit f).length ≤ B) :
    run (load B) (ld [36,35,29] [encCircuit f,bank,rs]) = st f.gates rs bank (encCircuit f) [] := by
  let s : Store 42 := ld [36,35,29] [encCircuit f,bank,rs]
  let u := Function.update s (27 : Fin 42) (encCircuit f)
  let gs := encGates f.gates
  let os := encodeTuple (f.outs.map unary)
  have he : encCircuit f = encodeTuple [gs,os] := rfl
  have hz := hc
  rw [he,PRFMAC.length_two] at hz
  have hu : Prim.apply (.copy 27 36) s = u := by simp [Prim.apply,s,u,ld,updApp]
  have hr : run (rdL 27 12 (B+1) [1,11]) u = Function.update (updApp u [1,11] [gs,os]) 27 [] := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw;simp only [List.mem_cons,List.not_mem_nil,or_false] at hw;rcases hw with rfl|rfl <;> omega
    · simp [u,he]
    · simp [u,s,ld,updApp]
  change run (load B) s = _
  rw [load,run_seq,run_prim,hu,run_seq,hr]
  funext r
  rw [EtMR.run_keepP]
  by_cases hh : r ∈ keep
  · simp only [if_pos hh]
    simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [st,keep,u,s,gs,ld,updApp]
  · simp only [if_neg hh]
    simp only [keep,List.mem_cons,List.not_mem_nil,or_false,not_or] at hh
    obtain ⟨a,b,c,d,e⟩ := hh
    simp [st,keep,ld,updApp,a,b,c,d,e]

def core (p : Params) (pw : Word) (κ ι B : ℕ) : Prog 42 := load B ⨾
  loop p pw κ ι 0 p.gates ⨾ PrepTail.core p κ B
noncomputable def finish (p : Params) (pw : Word) (κ ι B : ℕ) :=
  parseM [36,35,29] (core p pw κ ι B) (B+1) B

theorem cert (p : Params) (pw : Word) (κ ι B : ℕ) : (core p pw κ ι B).LoopFree ∧
    (core p pw κ ι B).CoinFree ∧ pcount (core p pw κ ι B) ≤
      (1+(2*(8*(B+1)+2)+1)+43)+(p.gates*gateBound p pw κ ι+1)+
        (30*(B+3)+(p.inputs+1)*(3*PrepBank.bits p κ+2+3000*(κ+1))+5) := by
  have a := PrepGates.cert p pw κ ι 0 p.gates (by simp)
  have b := PrepTail.cert p κ B
  have h := cf_rdL (27 : Fin 42) 12 (B+1) [1,11]
  have hh := EtMR.cf_keepP keep
  have hk := EtMR.pcount_keepP keep
  exact ⟨⟨⟨trivial,lf_rdL ..,EtMR.lf_keepP _⟩,a.1,b.1⟩,
    by simp_all [core,load,CoinFree,coinFreeB],by
      simp only [core,load,pcount,pcount_rdL,List.length_cons,List.length_nil]
      have ha := a.2.2;have hb := b.2.2;omega⟩

theorem run_finish (p : Params) (k κ ι j B : ℕ) (F : Word → Word → Word) (f : Circuit)
    (hf : IsCircuit p f) (x bank seed : Word) (hs : seed.length = OneShotSeed.count p κ)
    (hb : HandlerSeed.Cached ι p.gates κ bank) :
    let rs := encodeTuple (PrepBank.records p ι κ j seed (val f x))
    let pw := PRF.paramsWord (prfParams k κ ι)
    (encodeTuple [encCircuit f,bank,rs]).length ≤ B →
    (finish p pw κ ι B).run (encodeTuple [encCircuit f,bank,rs]) =
      PMF.pure (HybridBatch.queue (HybridBatch.seedEnv p ι κ F j f x bank seed) k f) := by
  intro rs pw hn
  obtain ⟨h,hh⟩ := hb
  let E := HybridBatch.seedEnv p ι κ F j f x bank seed
  let acc := encodeTuple ((HybridBatch.groups E pw 0 f.gates).flatten.map Prod.fst)
  have hz := hn
  rw [PRFMAC.length_three] at hz
  have hc : (encCircuit f).length ≤ B := by omega
  rw [finish,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2.1 _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw;rcases hw with rfl|rfl|rfl <;> omega) hn]
  have hl := run_loop ι κ k j F f x bank seed hs h hh f.gates 0 (by simp [hf.1])
    (fun g hg => ⟨(hf.2.1 g hg).1.le,(hf.2.1 g hg).2.le⟩) (encCircuit f) []
  rw [hf.1,host_zero,← hh] at hl
  change run (loop p pw κ ι 0 p.gates) (st f.gates rs bank (encCircuit f) []) = st [] rs [] (encCircuit f) acc at hl
  rw [core,run_seq,run_load _ _ _ _ hc,run_seq,hl]
  rw [PrepTail.run_core ι κ j B seed (val f x) (encCircuit f) _ hc
    (by simp [st,keep,ld,updApp]) (by simp [st,keep,ld,updApp]) (by simp [st,keep,ld,updApp])
    (by simp [st,keep,ld,updApp,rs])]
  rfl

def clearBound (p : Params) (κ : ℕ) := 2*(3*nW p)+2*circuitBound p+2*HandlerSeed.L κ p.gates+2*OneShotSeed.count p κ+4
def finishBound (p : Params) (κ : ℕ) := 2*circuitBound p+2*HandlerSeed.L κ p.gates+2*PrepBank.space p κ+3
noncomputable def machine (p : Params) (k κ ι j : ℕ) (b : Bool) (T : ℕ) :=
  (PrepLoad.machine p b (KernelGuard.bound p κ T)).andThenLin
    ((PrepBank.machine p κ j (clearBound p κ)).andThenLin
      (finish p (PRF.paramsWord (prfParams k κ ι)) κ ι (finishBound p κ)))

theorem prepares (p : Params) (k κ ι j : ℕ) (b : Bool) (T : ℕ) (F : Word → Word → Word) :
    HybridReduction.Prepares (machine p k κ ι j b T) p k κ ι j F b T := by
  intro q bank seed f x hq hb hcache hs hp
  obtain ⟨hf,hx⟩ := OneShotParse.parse_valid hp
  have hw : (f.wires x).length = nW p := by rw [length_wires,hf.1,hx]
  have hbits (ws : Word) : (ClearWires.bank ws).length ≤ 3*ws.length := by
    have h := Glue.length_encodeTuple_le (ws.map fun b => [b]) 1 (by intro a ha;obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; simp)
    simpa [ClearWires.bank,Nat.mul_comm] using h
  have hclear := hbits (f.wires x)
  rw [hw] at hclear
  have hc := encCircuit_le f hf
  have hbank := PrepBank.bank_bound p ι κ j seed (val f x)
  rw [machine,Machine.run_andThenLin,PrepLoad.run_machine hp bank seed _ (by
    simp only [KernelGuard.orig,KernelGuard.bound,PRFMAC.length_three,List.length_cons];omega),PMF.pure_bind,
    Machine.run_andThenLin,PrepBank.run_machine p ι κ j _ f x bank seed hf hx hs (by
    rw [PRFMAC.length_four];unfold clearBound;omega),PMF.pure_bind]
  exact run_finish p k κ ι j _ F f hf x bank seed hs hcache (by rw [PRFMAC.length_three];unfold finishBound;omega)

end Foundations.Yao.PrepMachine

import Definitions.Def_Foundations_Yao_AuthRedRecover
import Definitions.Def_Foundations_Yao_OutputRoute

/-! Route the recovered wire records to all circuit outputs, in circuit order,
while retaining the adversary output and the reference word. -/
namespace Foundations.Yao.AuthRedRoute
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib GlueP ElGamalM PrepWriter

abbrev W := List Bool
def writer (N : ℕ) := tuple [tuple [slice 5 0 N,slice 3 0 N],slice 2 0 N]
def code (N : ℕ) := rdL (1 : Fin 42) 7 (N+1) [4,5] ⨾ (writer N).code 0
noncomputable def start (N : ℕ) := parseM [1,2,3] (code N) (N+1) N
theorem cert (N : ℕ) : (code N).LoopFree ∧ (code N).CoinFree :=
  ⟨⟨lf_rdL ..,(writer N).lf 0⟩,SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) ((writer N).cf 0)⟩

theorem run_start (N : ℕ) (f : Circuit) (aux bank : W)
    (hb : (encodeTuple [encCircuit f,aux,bank]).length ≤ N) :
    (start N).run (encodeTuple [encCircuit f,aux,bank]) =
      PMF.pure (encodeTuple [encodeTuple [OutputRoute.addresses f.outs,bank],aux]) := by
  have hh := hb
  change (encodeTuple [encodeTuple [encGates f.gates,OutputRoute.addresses f.outs],aux,bank]).length ≤ N at hh
  simp only [PRFMAC.length_three,PRFMAC.length_two] at hh
  have hc : (encCircuit f).length ≤ N := by rw [PRFMAC.length_three] at hb;omega
  let s := ld ([1,2,3] : List (Fin 42)) [encCircuit f,aux,bank]
  let u := Function.update (updApp s [4,5] [encGates f.gates,OutputRoute.addresses f.outs]) (1 : Fin 42) []
  have h : run (rdL 1 7 (N+1) [4,5]) s = u := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega
    · simp [s,ld,updApp,encCircuit,OutputRoute.addresses];rfl
    · simp [s,ld,updApp]
  rw [start,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> omega) hb]
  change PMF.pure (run (code N) s 41) = _
  rw [code,run_seq,h,(writer N).run_code _ _ (by simp [u,s,ld,updApp])]
  simp [writer,value_tuple,put,QueryBytes.enc_zero,slice,env,port,u,s,ld,updApp,
    List.take_of_length_le (by omega : (OutputRoute.addresses f.outs).length ≤ N),
    List.take_of_length_le (by omega : bank.length ≤ N),List.take_of_length_le (by omega : aux.length ≤ N)]

noncomputable def machine (p : Params) (κ N : ℕ) :=
  (start N).andThenLin (Carry.onFirst (OutputRoute.machine (PrepBank.bits p κ) (nW p) p.outputs) (start N).time)

theorem run_machine (p : Params) (ι κ j N : ℕ) (f : Circuit) (aux seed : W) (V : ℕ → Bool)
    (hf : IsCircuit p f)
    (hb : (encodeTuple [encCircuit f,aux,encodeTuple (PrepBank.records p ι κ j seed V)]).length ≤ N) :
    let rs := PrepBank.records p ι κ j seed V
    (machine p κ N).run (encodeTuple [encCircuit f,aux,encodeTuple rs]) =
      PMF.pure (encodeTuple [Turing.MultiTapeTM.frame (encodeTuple (f.outs.map fun w => rs.getD w [])),aux]) := by
  intro rs
  have hl : rs.length = nW p := by simp [rs,PrepBank.records,PrepBank.length_pack,HybridLayout.wires]
  have hn : rs ≠ [] := by intro he;rw [he] at hl;simp [nW] at hl;omega
  let arg := encodeTuple [OutputRoute.addresses f.outs,encodeTuple rs]
  let tailW := encodeTuple [aux]
  have ha := run_start N f aux (encodeTuple rs) hb
  have hlen := MLoop.length_le_time_of_mem_run (start N) _ (encodeTuple [arg,aux]) (by rw [ha];simp [arg])
  have hr := OutputRoute.run_machine (PrepBank.bits p κ) (nW p) rs f.outs
    (PrepBank.bound_pack j 0 _ (HybridLayout.good p ι κ seed V)) hn hl.le
    (fun w hw => hl ▸ hf.2.2.2 w hw)
  rw [hf.2.2.1] at hr
  rw [machine,Machine.run_andThenLin,ha,PMF.pure_bind]
  change (Carry.onFirst _ _).run (Turing.MultiTapeTM.frame arg ++ tailW) = _
  rw [Carry.run_onFirst _ _ arg tailW hlen,show (OutputRoute.machine _ _ _).run arg = _ from hr,PMF.pure_map]
  rfl

end Foundations.Yao.AuthRedRoute

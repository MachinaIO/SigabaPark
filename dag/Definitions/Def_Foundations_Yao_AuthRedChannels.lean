import Definitions.Def_Foundations_Yao_AuthRedOrdinary

/-! The ordinary and public channels satisfy the stateful forwarding contract.
The two public handlers carry the encoded private state through verbatim. -/
namespace Foundations.Yao.AuthRedChannels
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GlueP GGMHM ElGamalM PrepWriter Cslib

abbrev W := List Bool
def pubWriter (reply : W) (N : ℕ) := tuple [lit reply, slice 2 0 N]
noncomputable def publicM (reply : W) (N : ℕ) :=
  parseM [1,2] ((pubWriter reply N).code 0) (N+1) (4*N+2)

theorem run_public (reply q st : W) (N : ℕ) (hq : q.length ≤ N) (hs : st.length ≤ N) :
    (publicM reply N).run (encodeTuple [q,st]) = PMF.pure (encodeTuple [reply,st]) := by
  rw [publicM,run_parseM _ (by unfold Reserved;decide) _ ((pubWriter reply N).lf 0)
    ((pubWriter reply N).cf 0) _ _ _ rfl
    (by intro w hw; simp at hw;rcases hw with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega),
    (pubWriter reply N).run_code _ _ (by simp [ld,updApp])]
  simp [pubWriter,value_tuple,put,lit,QueryBytes.enc_zero,slice,env,port,ld,updApp,List.take_of_length_le hs]

theorem cost_public (reply : W) (N : ℕ) :
    (publicM reply N).cost ≤ KM*((4*N+2)+2*(8*(N+1)+2)+2*(2*(reply.length+1)+1+
      (2*(0+6*N+5)+1+1))+2)^2 := by
  apply (cost_parseM_le [1,2] ((pubWriter reply N).lf 0) (N+1) (4*N+2)).trans
  simp only [List.length_cons,List.length_nil] 
  gcongr
  exact (pubWriter reply N).count 0

theorem ordinary {p : Params} {k κ ι : ℕ} {g : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) g F) (j T : ℕ) (h : W → W) (q : W)
    (s : AuthRedInline.S p κ) (hq : q.length ≤ T) (hs : AuthRedInline.Valid p s) :
    Relay.FwdRuns (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z)))
      (AuthRedHandler.routine (AuthRedOrdinary.machine p k κ ι j T (g.machine PRF.Alg.eval)) T
        (AuthRedChannel.bound p κ) (κ+1) (HostBatch.points ι p.gates))
      (Inline.layout q [] (AuthRedChannel.encode p κ s))
      fun u => (AuthRedInline.joint p ι κ F j h (0,q) (s,u)).map
        fun r => (Inline.layout q r.1 (AuthRedChannel.encode p κ r.2.1),r.2.2) :=
  AuthRedChannel.channel p ι κ F j h 0 _ T (κ+1) _ (HostBatch.point_width ι p.gates) q s hq hs
    (AuthRedOrdinary.law hc j T h q s hq hs)

theorem publicChannel (p : Params) (κ ι j T : ℕ) (F : W → W → W) (h : W → W)
    (q : W) (s : AuthRedInline.S p κ) (hq : q.length ≤ T) (hs : AuthRedInline.Valid p s)
    (o : Fin 4) (ho : o = 1 ∨ o = 2) :
    let reply := if o = 1 then paramsWord p else []
    Relay.FwdRuns (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z)))
      (AuthRedHandler.routine (publicM reply (T+AuthRedChannel.bound p κ)) T
        (AuthRedChannel.bound p κ) 0 [])
      (Inline.layout q [] (AuthRedChannel.encode p κ s))
      fun u => (AuthRedInline.joint p ι κ F j h (o,q) (s,u)).map
        fun r => (Inline.layout q r.1 (AuthRedChannel.encode p κ r.2.1),r.2.2) := by
  intro reply
  apply AuthRedChannel.channel p ι κ F j h o _ T 0 [] (by simp) q s hq hs
  have hh := AuthRedChannel.length_encode p κ s hs
  have e := run_public reply q (AuthRedChannel.encode p κ s) (T+AuthRedChannel.bound p κ) (by omega) (by omega)
  rcases ho with rfl|rfl <;>
    simpa [HostBatch.reply,Prog.encodeTuple_nil,AuthRedInline.localO,AuthRedDriver.oracle,reply] using e

end Foundations.Yao.AuthRedChannels

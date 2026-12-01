import Definitions.Def_Foundations_SealedTagFinalRequest
import Definitions.Def_Foundations_SealedTagFinalDecision
import Definitions.Def_Foundations_SealedTagPadDriver

/-! Read the attempted nonce through the very same external PRF port and verify against the live transcript. -/
namespace Foundations.SealedTagFinalExchange
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire)
open SealedTagAppendTape (state publicLog)
open SealedTagPadExchange (Params)
def D (a : Params) := a.B+a.S+a.T+a.n+SealedTagPadDriver.width a+1
noncomputable def P (a : Params) := SealedTagFinalRequest.machine (D a)
noncomputable def N (a : Params) (t : ℕ) := SealedTagFinalDecision.machine a.p a.I a.k (D a) a.H a.v a.n t
noncomputable def C (a : Params) := carrier (16*(D a+1))
noncomputable def port (a : Params) (t : ℕ) (bank : Machine) (hp : (P a).tapes≤bank.tapes) (hn : (N a t).tapes≤bank.tapes) :=
  ExchangeRoutine.routine (C a) (ops:=1) 0 bank (P a) (N a t) hp hn a.T a.n (4*nn (C a)+4+(P a).cost+(N a t).cost) false
theorem transaction {σ : Type} (a : Params) (O : Fin 1 × W → StateT σ PMF W) (t : ℕ) (bank : Machine) (hp hn)
    (q : W) (rs : History) (hq : q.length≤a.T) (hs : (state rs).length≤a.S)
    (count : rs.length≤a.H) (each : ∀ r∈rs,(wire r).length≤SealedTagPadDriver.width a) :
    Relay.FwdRuns O (port a t bank hp hn) (Inline.layout q [] (state rs)) (fun u =>
      (O (0,GaloisRoundPacket.field q) u).bind fun z =>
        (SealedTagFinalDecision.verdict a.p a.I a.k a.v a.n t q (z.1.take a.n) (rs.map wire)).map
          (fun b => (Inline.layout q [b] (state []),z.2))) := by
  let K := 4*nn (C a)+4+(P a).cost+(N a t).cost
  have wid := width_eq (16*(D a+1))
  change nn (C a)=nn (carrier 0)+4096*(16*(D a+1)) at wid
  have sz : a.S+a.T+a.n+SealedTagPadDriver.width a+(MAC.paramsWord a.p).length+a.k.length≤D a := by
    dsimp [D,Params.B];omega
  have cap : CommitQuery.limit (C a) a.n=a.n := Nat.min_eq_left (by omega)
  have clip : q.take (a.T+1)=q := List.take_of_length_le (by omega)
  have iv := GaloisRoundPacket.size q
  have log : (publicLog rs).length≤a.S := by simp [state,GGM.length_encodeTuple'] at hs;omega
  let out := fun ans : W => (SealedTagFinalDecision.verdict a.p a.I a.k a.v a.n t q (ans.take a.n) (rs.map wire)).map
    (fun b => ([b],state []))
  have h := NonceRouteExchange.step (C a) O 0 bank (P a) (N a t) hp hn a.T a.n K q (state rs) (GaloisRoundPacket.field q)
    (encodeTuple [q,publicLog rs]) (by omega) (by omega) (by dsimp [K];omega)
    (by have := (P a).time_le_cost;dsimp [K];omega) (by have := (N a t).time_le_cost;dsimp [K];omega)
    (by simp [LocalRoutine.input,clip,GGM.length_encodeTuple',K];omega) (by
      simpa [P,LocalRoutine.input,clip] using SealedTagFinalRequest.request (D a) q rs (by omega) (by omega))
    (by omega) (by simp [GGM.length_encodeTuple'];omega) out (by
      intro ans
      simpa only [N,out,publicLog,cap,←encodeTuple_cons,PMF.map_comp,Function.comp_def] using SealedTagFinalDecision.decision
        a.p a.I a.k (D a) a.H a.v a.n t q (ans.take a.n) (rs.map wire) (by omega) (by omega) (by omega) (by omega)
        (List.length_take_le ..) (log.trans (by omega)) (by simpa using count) (by
          intro w hw;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw;exact (each r hr).trans (by omega))) (by
      intro ans z hz
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      change 1<nn (C a) ∧ 3<nn (C a);omega)
  simpa only [K,port,out,PMF.map_comp,Function.comp_def] using h
end Foundations.SealedTagFinalExchange

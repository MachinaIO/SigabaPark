import Definitions.Def_Foundations_GaloisRoundReply
import Definitions.Def_Foundations_OneAssociatedPrivacyExchange

/-! Physical encryption port for adaptive GCM word requests. The subkey stays on the handler tape. -/
namespace Foundations.GaloisRoundExchange
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
structure Params where
  T : ℕ
  B : ℕ
  L : ℕ
  t : ℕ
namespace Params
def R (a : Params) := (a.L+1)*128
def N (a : Params) := a.T+a.R+128
noncomputable def M (a : Params) := GaloisRuntimeStream.prepare a.B a.L
noncomputable def F (a : Params) := GaloisStreamSeal.machine a.B a.L a.t
noncomputable def prep (a : Params) := GaloisRoundPacket.machine a.N a.B a.L
noncomputable def post (a : Params) := GaloisRoundReply.machine a.N a.B a.L a.t
noncomputable def C (a : Params) := carrier (64*(a.N+1)+a.M.time+a.F.time)
noncomputable def port (a : Params) (bank : Machine) (hp : a.prep.tapes≤bank.tapes) (hn : a.post.tapes≤bank.tapes) :=
  ExchangeRoutine.routine a.C (ops:=1) 0 bank a.prep a.post hp hn a.T a.R (4*nn a.C+4+a.prep.cost+a.post.cost) false
end Params
noncomputable def batch (a : Params) (key q : W) :=
  (ElGamalM.run_pure_of_det a.M (GaloisAdaptiveStream.deterministic a.B a.L) (encodeTuple [key,GaloisRoundPacket.field q])).choose
theorem addresses (a : Params) (key q : W) :
    a.M.run (encodeTuple [key,GaloisRoundPacket.field q])=PMF.pure (batch a key q) :=
  (ElGamalM.run_pure_of_det a.M (GaloisAdaptiveStream.deterministic a.B a.L) (encodeTuple [key,GaloisRoundPacket.field q])).choose_spec
noncomputable def result (a : Params) (key q reply : W) :=
  a.F.run (encodeTuple [key,reply.take a.R,GaloisRoundPacket.ad q,GaloisRoundPacket.msg q])
theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (bank : Machine) (hp hn)
    (key q : W) (hk : key.length≤128) (hq : q.length≤a.T) :
    Relay.FwdRuns O (a.port bank hp hn) (Inline.layout q [] key)
      (fun u => (O (0,batch a key q) u).bind fun z =>
        (result a key q z.1).map fun w => (Inline.layout q w key,z.2)) := by
  let C := a.C
  let K := 4*nn C+4+a.prep.cost+a.post.cost
  have wid := width_eq (64*(a.N+1)+a.M.time+a.F.time)
  change nn C=nn (carrier 0)+4096*(64*(a.N+1)+a.M.time+a.F.time) at wid
  have dims : a.T+a.R+128=a.N := rfl
  have clip : q.take (a.T+1)=q := List.take_of_length_le (by omega)
  have cap : CommitQuery.limit C a.R=a.R := Nat.min_eq_left (by omega)
  have hr : (batch a key q).length≤a.M.time := MLoop.length_le_time_of_mem_run a.M (encodeTuple [key,GaloisRoundPacket.field q]) _ (by rw [addresses];simp)
  have ad := (GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq)
  change (GaloisRoundPacket.ad q).length≤a.T at ad
  have msg := (GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq))
  change (GaloisRoundPacket.msg q).length≤a.T at msg
  let out := fun b => (result a key q b).map fun w => (w,key)
  have h := NonceRouteExchange.step C O 0 bank a.prep a.post hp hn a.T a.R K q key (batch a key q)
    (GaloisRoundPacket.saved key q) (by omega) (by omega) (by dsimp [K];omega)
    (by have := a.prep.time_le_cost;dsimp [K];omega) (by have := a.post.time_le_cost;dsimp [K];omega)
    (by simp [LocalRoutine.input,clip,GGM.length_encodeTuple',K];omega) (by
      simp only [Params.prep,LocalRoutine.input,Bool.false_eq_true,ite_false,clip,GaloisRoundPacket.law a.N a.B a.L key q (by omega) (by omega)]
      change (a.M.run _).map _=_
      rw [addresses,PMF.pure_map]) (by omega) (by simp [GaloisRoundPacket.saved,GGM.length_encodeTuple'];omega) out (by
      intro ans
      simpa only [Params.post,Params.F,result,out,GaloisRoundPacket.saved,←encodeTuple_cons,PMF.map_comp,Function.comp_def,cap] using
        GaloisRoundReply.law a.N a.B a.L a.t (ans.take a.R) key (GaloisRoundPacket.ad q) (GaloisRoundPacket.msg q)
          ((List.length_take_le ..).trans (by omega)) (by omega) (by omega) (by omega)) (by
      intro ans z hz
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have len := ElGamalM.length_le_time_of_mem a.F _ _ hw
      dsimp;omega)
  simpa only [Params.port,C,K,out,PMF.map_comp,Function.comp_def] using h
end Foundations.GaloisRoundExchange

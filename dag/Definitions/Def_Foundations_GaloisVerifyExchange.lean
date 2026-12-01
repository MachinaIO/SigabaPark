import Definitions.Def_Foundations_GaloisVerifyReply
import Definitions.Def_Foundations_GaloisVerifyPacket
import Definitions.Def_Foundations_GaloisRoundExchange
import Definitions.Def_Foundations_OneAssociatedPrivacyExchange

/-! Check the submitted tag against a fresh GHASH on the submitted ciphertext using the shared hash key. -/
namespace Foundations.GaloisVerifyExchange
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisRoundExchange (Params)
noncomputable def prep (a : Params) := GaloisVerifyPacket.machine a.N a.B a.L
def auth (a : Params) : Params := ⟨a.T,a.B,0,a.t⟩
noncomputable def F (a : Params) := GaloisTagDispatch.machine a.B a.t
noncomputable def post (a : Params) := GaloisVerifyReply.machine a.N a.B a.t
noncomputable def C (a : Params) := carrier (64*(a.N+1)+a.M.time+(F a).time)
noncomputable def port (a : Params) (bank : Machine) (hp : (prep a).tapes≤bank.tapes) (hn : (post a).tapes≤bank.tapes) :=
  ExchangeRoutine.routine (C a) (ops:=1) 0 bank (prep a) (post a) hp hn a.T a.R (4*nn (C a)+4+(prep a).cost+(post a).cost) false
noncomputable def result (a : Params) (key q reply : W) :=
  ((F a).run (encodeTuple [key,GaloisRoundPacket.ad q,GaloisRoundPacket.msg q,reply.take a.R])).map (fun tag => [decide (tag=GaloisVerifyPacket.claim q)])
theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (bank : Machine) (hp hn)
    (key q : W) (hk : key.length≤128) (hq : q.length≤a.T) :
    Relay.FwdRuns O (port a bank hp hn) (Inline.layout q [] key)
      (fun u => (O (0,GaloisRoundExchange.batch a key q) u).bind fun z =>
        (result a key q z.1).map fun w => (Inline.layout q w key,z.2)) := by
  let C := GaloisVerifyExchange.C a
  let K := 4*nn C+4+(prep a).cost+(post a).cost
  have wid := width_eq (64*(a.N+1)+a.M.time+(F a).time)
  change nn C=nn (carrier 0)+4096*(64*(a.N+1)+a.M.time+(F a).time) at wid
  have dims : a.T+a.R+128=a.N := rfl
  have clip : q.take (a.T+1)=q := List.take_of_length_le (by omega)
  have cap : CommitQuery.limit C a.R=a.R := Nat.min_eq_left (by omega)
  have hr : (GaloisRoundExchange.batch a key q).length≤a.M.time := MLoop.length_le_time_of_mem_run a.M (encodeTuple [key,GaloisRoundPacket.field q]) _ (by rw [GaloisRoundExchange.addresses];simp)
  have ad := (GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq)
  change (GaloisRoundPacket.ad q).length≤a.T at ad
  have msg := (GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq))
  change (GaloisRoundPacket.msg q).length≤a.T at msg
  have claim := (GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq)))
  change (GaloisVerifyPacket.claim q).length≤a.T at claim
  let out := fun b => (result a key q b).map fun w => (w,key)
  have h := NonceRouteExchange.step C O 0 bank (prep a) (post a) hp hn a.T a.R K q key (GaloisRoundExchange.batch a key q)
    (GaloisVerifyPacket.saved key q) (by omega) (by omega) (by dsimp [K];omega)
    (by have := (prep a).time_le_cost;dsimp [K];omega) (by have := (post a).time_le_cost;dsimp [K];omega)
    (by simp [LocalRoutine.input,clip,GGM.length_encodeTuple',K];omega) (by
      simp only [prep,LocalRoutine.input,Bool.false_eq_true,ite_false,clip,GaloisVerifyPacket.law a.N a.B a.L key q (by omega) (by omega)]
      change (a.M.run _).map _=_
      rw [GaloisRoundExchange.addresses,PMF.pure_map]) (by omega) (by simp [GaloisVerifyPacket.saved,GGM.length_encodeTuple'];omega) out (by
      intro ans
      simpa only [post,F,result,out,GaloisVerifyPacket.saved,←encodeTuple_cons,PMF.map_comp,Function.comp_def,cap] using
        GaloisVerifyReply.law a.N a.B a.t (ans.take a.R) key (GaloisRoundPacket.ad q) (GaloisRoundPacket.msg q) (GaloisVerifyPacket.claim q)
          ((List.length_take_le ..).trans (by omega)) (by omega) (by omega) (by omega) (by omega)) (by
      intro ans z hz
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨tag,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
      dsimp;omega)
  simpa only [port,C,K,out,PMF.map_comp,Function.comp_def] using h
end Foundations.GaloisVerifyExchange

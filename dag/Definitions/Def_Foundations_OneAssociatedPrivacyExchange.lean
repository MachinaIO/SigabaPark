import Definitions.Def_Foundations_OneAssociatedPrivacyReply

/-! Forward a Left/Right challenge to the external cipher, sign the resulting
ciphertext and AD locally, and store the replay word. -/
set_option maxRecDepth 4096
namespace Foundations.OneAssociatedPrivacyExchange
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open OneAssociatedGame (W Params)
open OneAssociatedPrivacyRequest (fields)
def span (T R tag : ℕ) := 32*(T+R+tag+1)
noncomputable def scale (p : Params) (T R : ℕ) (I : Impl MAC.sig) (k : W) :=
  span T R (I.machine MAC.Alg.sign).time + T+R+(MAC.paramsWord p.mac).length+k.length+(I.machine MAC.Alg.sign).time+1
noncomputable def handler (p : Params) (T R : ℕ) (I : Impl MAC.sig) (k : W) :=
  let N := scale p T R I k
  let P := OneAssociatedPrivacyRequest.machine p N
  let S := OneAssociatedPrivacyReply.machine N p.mac I k
  let C := carrier N
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R (4*nn C+4+P.cost+S.cost) false
theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (T R : ℕ) (I : Impl MAC.sig) (k q : W) (cs : List W)
    (req flag d : W) (hq : q.length≤T) (hs : (encodeTuple cs).length≤ span T R (I.machine MAC.Alg.sign).time)
    (hr : req.length≤4*scale p T R I k+2) (hf : flag.length≤1) (hd : d.length≤T)
    (hp : fields (OneAssociatedSemantic.parse p q cs) (encodeTuple cs) = (req,encodeTuple [flag,d,encodeTuple cs])) :
    Relay.FwdRuns O (handler p T R I k) (Inline.layout q [] (encodeTuple cs))
      (fun u => (O (0,req) u).bind fun (a,v) =>
        (OneAssociatedPrivacyReply.outcome p.mac I k flag (a.take R) d (encodeTuple cs)).map (fun z => (Inline.layout q z.1 z.2,v))) := by
  let N := scale p T R I k
  let P := OneAssociatedPrivacyRequest.machine p N
  let S := OneAssociatedPrivacyReply.machine N p.mac I k
  let C := carrier N
  let B := 4*nn C+4+P.cost+S.cost
  have width := width_eq N
  change nn C=nn (carrier 0)+4096*N at width
  have hn : 1≤N ∧ T+1≤N ∧ R≤N ∧ (MAC.paramsWord p.mac).length≤N ∧ k.length≤N ∧
      (I.machine MAC.Alg.sign).time≤N ∧ (encodeTuple cs).length≤N := by dsimp [N,scale];omega
  have tq : q.take (T+1)=q := List.take_of_length_le (by omega)
  have cap : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  change req.length≤4*N+2 at hr
  apply NonceRouteExchange.step (out:=fun a => OneAssociatedPrivacyReply.outcome p.mac I k flag (a.take R) d (encodeTuple cs))
    C O 0 (padded P S) P S (pad_left ..) (pad_right ..) T R B q (encodeTuple cs) req (encodeTuple [flag,d,encodeTuple cs])
    (by omega) (by omega) (by dsimp [B];omega) (by have h := Machine.time_le_cost P;dsimp [B];omega)
    (by have h := Machine.time_le_cost S;dsimp [B];omega)
  · simp only [LocalRoutine.input,B,tq,Bool.false_eq_true,ite_false,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil];omega
  · simpa only [LocalRoutine.input,tq,Bool.false_eq_true,ite_false,P,hp] using OneAssociatedPrivacyRequest.law p N q cs (by omega) (by omega)
  · omega
  · rw [GGM.length_encodeTuple' [flag,d,encodeTuple cs]];simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  · intro a
    simpa only [S,cap,←encodeTuple_cons] using OneAssociatedPrivacyReply.law N p.mac I k (a.take R) flag d (encodeTuple cs)
      (by omega) (by omega) (by omega) ((List.length_take_le ..).trans (by omega)) (by omega) (by omega) (by omega)
  · intro a z hz
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have l := (ElGamalR.length_out1_le I MAC.Alg.sign _ _ t ht).trans hn.2.2.2.2.2.1
    have ar := List.length_take_le R a
    have loglen := hn.2.2.2.2.2.2
    rw [GGM.length_encodeTuple'] at loglen
    unfold OneAssociatedPrivacyReply.output
    split <;> simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,Prod.fst,Prod.snd] <;> omega
end Foundations.OneAssociatedPrivacyExchange

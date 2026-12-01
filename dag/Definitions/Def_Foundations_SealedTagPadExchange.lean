import Definitions.Def_Foundations_SealedTagPadResponse
import Definitions.Def_Foundations_RandomNonceExchange

/-! One real PRF-side encryption transaction: fresh IV, external counter pad, local MAC and private replay log. -/
namespace Foundations.SealedTagPadExchange
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire record)
open SealedTagAppendTape (state)
structure Params where
  p : MAC.Params
  I : Impl MAC.sig
  k : W
  T : ℕ
  H : ℕ
  S : ℕ
  v : ℕ
  n : ℕ
namespace Params
def B (a : Params) := 32*(a.T+a.S+a.v+a.n+(a.I.machine MAC.Alg.sign).time+a.k.length+
  (MAC.paramsWord a.p).length+SealedTagSigningGate.dummyLen a.p+1)
noncomputable def pre (a : Params) := SealedTagPadRequest.machine a.p a.B a.H a.v
noncomputable def post (a : Params) := SealedTagPadResponse.machine a.B a.p a.I a.k
noncomputable def C (a : Params) := carrier (256*(a.B+1)+a.post.time)
noncomputable def handler (a : Params) (M : Machine) (hp : a.pre.tapes≤M.tapes) (hn : a.post.tapes≤M.tapes) :=
  ExchangeRoutine.routine a.C (ops:=1) 0 M a.pre a.post hp hn a.T a.n (4*nn a.C+4+a.pre.cost+a.post.cost) false
end Params
noncomputable def sample (a : Params) (msg : W) (rs : History) := (uniformWord a.v).map (fun iv =>
  (iv,encodeTuple [iv,SealedTagTrialRequest.saved a.p 0 msg rs]))
theorem tagLength (a : Params) (m t : W) (h : t∈(MAC.sign a.p a.I a.k m).support) : t.length≤(a.I.machine MAC.Alg.sign).time := by
  rw [MAC.sign,Glue.out1_eq_map _ _ rfl] at h
  obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  exact (ElGamalM.length_dec1_le _).trans (ElGamalM.length_le_time_of_mem _ _ _ hr)
theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (M : Machine) (hp hn)
    (m : W) (rs : History) (hm : m.length≤a.T) (hs : (state rs).length≤a.S) :
    let msg := SealedTagTrialCap.message a.p a.H m rs
    Relay.FwdRuns O (a.handler M hp hn) (Inline.layout m [] (state rs))
      (fun u => (uniformWord a.v).bind fun iv => (O (0,iv) u).bind fun z =>
        (SealedTagPadResponse.outcome a.p a.I a.k (z.1.take a.n) iv msg rs).map (fun r => (Inline.layout m r.1 (state r.2),z.2))) := by
  intro msg
  let K := 4*nn a.C+4+a.pre.cost+a.post.cost
  let out := fun (q : W × W) (ans : W) => (SealedTagPadResponse.outcome a.p a.I a.k (ans.take a.n) q.1 msg rs).map
    (fun z => (z.1,state z.2))
  have wid := width_eq (256*(a.B+1)+a.post.time)
  change nn a.C=nn (carrier 0)+4096*(256*(a.B+1)+a.post.time) at wid
  have clip : m.take (a.T+1)=m := List.take_of_length_le (by omega)
  have raw : msg.length ≤ max a.T (SealedTagSigningGate.dummyLen a.p) := by
    dsimp only [msg,SealedTagTrialCap.message];split
    · simpa [SealedTagSigningGate.dummy] using Nat.le_max_right a.T (SealedTagSigningGate.dummyLen a.p)
    · exact hm.trans (Nat.le_max_left ..)
  have dims : a.T+a.S+a.v+a.n+(a.I.machine MAC.Alg.sign).time+a.k.length+(MAC.paramsWord a.p).length+
      SealedTagSigningGate.dummyLen a.p+1≤a.B := by dsimp [Params.B];omega
  have scale : 4*(a.T+a.v+(a.I.machine MAC.Alg.sign).time+SealedTagSigningGate.dummyLen a.p+1)≤a.B := by dsimp [Params.B];omega
  have cap : CommitQuery.limit a.C a.n=a.n := Nat.min_eq_left (by omega)
  have flag : (EtMM.flagW (decide (MAC.IsMsg a.p msg))).length≤1 := by cases decide (MAC.IsMsg a.p msg) <;> decide
  have postLaw (iv ans : W) (hi : iv.length=a.v) :=
    SealedTagPadResponse.response a.B a.p a.I a.k (ans.take a.n) iv msg rs (by omega) (by omega)
      ((List.length_take_le ..).trans (by omega)) (by omega) (by omega) (by omega) (by
        intro tag ht
        have bound := tagLength a msg tag ht
        simp [wire,record,GGM.length_encodeTuple',OTP.length_xorWord];omega)
  have h := RandomNonceExchange.step a.C O 0 M a.pre a.post hp hn a.T a.n K m (state rs) (sample a msg rs)
    (by omega) (by omega) (by dsimp [K];omega) (by have := a.pre.time_le_cost;dsimp [K];omega)
    (by have := a.post.time_le_cost;dsimp [K];omega) (by simp [LocalRoutine.input,clip,GGM.length_encodeTuple',K];omega)
    (by simpa [Params.pre,LocalRoutine.input,clip,sample,PMF.map_comp,Function.comp_def,msg] using
      SealedTagPadRequest.request a.p a.B a.H a.v m rs (by omega) (by omega) (by omega) (by omega)) (by
      intro q hq
      obtain ⟨iv,hi,rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      have hl := BitString.length_of_mem_support_uniformList hi
      simp [SealedTagTrialRequest.saved,GGM.length_encodeTuple'];omega) out (by
      intro q hq ans
      obtain ⟨iv,hi,rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      simpa only [Params.post,out,PMF.map_comp,Function.comp_def,cap,←encodeTuple_cons] using
        postLaw iv ans (BitString.length_of_mem_support_uniformList hi)) (by
      intro q hq ans z hz
      obtain ⟨iv,hi,rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      have eq := postLaw iv ans (BitString.length_of_mem_support_uniformList hi)
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have hit : encodeTuple [r.1,state r.2]∈(a.post.run (encodeTuple [ans.take a.n,iv,SealedTagTrialRequest.saved a.p 0 msg rs])).support := by
        rw [show a.post.run _=_ from eq]
        exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
      have len := ElGamalM.length_le_time_of_mem _ _ _ hit
      simp [GGM.length_encodeTuple'] at len
      dsimp;omega)
  simpa only [Params.handler,K,out,sample,PMF.bind_map,PMF.map_comp,Function.comp_def] using h
end Foundations.SealedTagPadExchange

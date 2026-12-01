import Definitions.Def_Foundations_ThresholdBLSFlatView
import Definitions.Def_Foundations_ThresholdBLSShamirShape

/-! One ordinary two-port machine forwards both adaptive channels and strips the singleton
owner frames from accepted Shamir signatures. -/
namespace Foundations.ThresholdBLSFlatRosterHost
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSOracle
open ThresholdBLSChoiceKernel (Inputs)
open ThresholdBLSRowTape ThresholdBLSSource
open ThresholdBLSGroupReply (order)
open ThresholdBLSRosterHandler (privateRecord)
open ThresholdBLSLocal (cap hash_run)
open ThresholdBLSShamirShape (one)
variable (p : Inputs)
noncomputable def reply (B : ℕ) := let G := ThresholdBLSScheduledReply.machine p (4*B+2)
  G.M.andThenLin (ThresholdBLSUnframe.machine G.bound)
noncomputable def procs (B : ℕ) : ThresholdGSPrivatePorts.Procs := ![reply p B,ThresholdBLSLocal.hash B]
variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module (F p.P) V] [Fintype V]
variable (mat : ThresholdBLSSelection.Row (one n d) → ThresholdSpanSharing.Form (F p.P) V)
theorem rejected (u r : V) (v h : W) (B : ℕ) (hr : (encodeTuple [[],h]).length≤B)
    (hp : (privateRecord p (one n d) mat u r v).length≤B) :
    (reply p B).run (encodeTuple [encodeTuple [[],h],privateRecord p (one n d) mat u r v])=PMF.pure [] := by
  have run := ThresholdBLSRosterHandler.rejected p (one n d) mat u r v h B hr hp
  rw [reply,Machine.run_andThenLin,show (ThresholdBLSScheduledReply.machine p (4*B+2)).M.run _=_ from run,PMF.pure_bind]
  exact ThresholdBLSUnframe.law _ [] (by simp [encodeTuple_nil])
theorem accepted (u r : V) (a h : F p.P) (v : W) (B : ℕ) (hn : n≤p.owners) (rows : (order (one n d)).length≤p.rows)
    (hr : (encodeTuple [sign p.P a h,encode p.P h]).length≤B) (hp : (privateRecord p (one n d) mat u r v).length≤B) :
    (reply p B).run (encodeTuple [encodeTuple [sign p.P a h,encode p.P h],privateRecord p (one n d) mat u r v])=
      PMF.pure (encodeTuple (List.ofFn fun j : Fin n => sign p.P (mat ⟨j,0⟩ (a,r+a • u)) h)) := by
  have ok := ThresholdBLSRosterHandler.accepted p (one n d) mat u r a h v B hn rows hr hp
  rw [ThresholdBLSShamirShape.singleton] at ok
  let G := ThresholdBLSScheduledReply.machine p (4*B+2)
  have f := Cascade.PacketChain.pure_fits G _ _ ok
  rw [reply,Machine.run_andThenLin,show G.M.run _=_ from ok,PMF.pure_bind,ThresholdBLSUnframe.law _ _ f]
  exact congrArg PMF.pure (ThresholdBLSFlatView.flat _)
variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
theorem handler (u r : V) (a : F p.P) (H : M → F p.P) (hn : n ≤ p.owners) (rows : (order (one n d)).length ≤ p.rows) (Q B : ℕ) (v : W)
    (hb : cap p.P≤B) (hp : (privateRecord p (one n d) mat u r v).length≤B) (z : Fin 2 × W) (log : List M) :
    ThresholdGSPrivatePorts.respond (procs p B) (cap p.P)
      (ThresholdBLSPairedHost.host (BLSForgery.handler p.P code Q (scalar p.P a) (scalar p.P ∘ H)) (g1Width p.P))
      (privateRecord p (one n d) mat u r v) z log=
    real p.P code (fun ss : Fin n → W => encodeTuple (List.ofFn ss)) (fun j => mat ⟨j,0⟩ (a,r+a • u)) H Q z log := by
  let priv := privateRecord p (one n d) mat u r v
  let L := g1Width p.P
  have sig (m : M) : p.P.val.g1 (a.val*(H m).val%p.P.val.q)=sign p.P a (H m) := by
    simp [sign,encode,ZMod.val_mul,mul_comm]
  have hashword (m : M) : p.P.val.g1 (H m).val=encode p.P (H m) := rfl
  have lens (m : M) : (sign p.P a (H m)).length = L := g1_len ..
  have lenh (m : M) : (encode p.P (H m)).length = L := g1_len ..
  have pair (s h : W) (hs : s.length≤L) (hh : h.length≤L) : (encodeTuple [s,h]).length≤cap p.P := by
    simp [cap,ThresholdBLSPairedHost.cap,GGM.length_encodeTuple',L] at *;omega
  have trunc (s h : W) (hs : s.length≤L) (hh : h.length≤L) :
      (encodeTuple [s,h]).take (cap p.P)=encodeTuple [s,h] := List.take_of_length_le (pair s h hs hh)
  have hg : L≤cap p.P := by simp [cap,L,ThresholdBLSPairedHost.cap];omega
  have denied (h : W) (hh : h.length≤L) :=
    rejected p mat u r v h B ((pair [] h (by simp) hh).trans hb) hp
  have admitted (m : M) := accepted p mat u r a (H m) v B hn rows
    ((pair _ _ (lens m).le (lenh m).le).trans hb) hp
  have cut_s (m : M) : (sign p.P a (H m)).take (g1Width p.P)=sign p.P a (H m) := List.take_of_length_le (lens m).le
  have cut_h (m : M) : (encode p.P (H m)).take (g1Width p.P)=encode p.P (H m) := List.take_of_length_le (lenh m).le
  have cut_h' (m : M) : (encode p.P (H m)).take (cap p.P)=encode p.P (H m) := List.take_of_length_le ((lenh m).le.trans hg)
  have cut_a (m : M) := trunc _ _ (lens m).le (lenh m).le
  have cut_d (m : M) := trunc [] _ (by simp) (lenh m).le
  have he := hash_run B [] _ (by simp) hp
  have hm' (m : M) := hash_run B _ _ ((lenh m).le.trans (hg.trans hb)) hp
  rcases z with ⟨port,q⟩
  fin_cases port <;> cases hm : decodeBy code q with
  | none =>
    simp [ThresholdGSPrivatePorts.respond,ThresholdBLSPairedHost.host,BLSForgery.handler,real,hm,
      procs,Function.comp_def,trunc,denied,he,ThresholdBLSLinear.scalar]
  | some m =>
    by_cases quota : log.length<Q <;>
      simp [ThresholdGSPrivatePorts.respond,ThresholdBLSPairedHost.host,BLSForgery.handler,real,hm,quota,
        procs,ThresholdBLSLinear.scalar,Function.comp_def,hashword,sig,cut_s,cut_h,cut_h',cut_a,cut_d,
        hm',denied _ (lenh m).le,admitted]

noncomputable def machine (I : Machine) (A : Machine 2) :=
  ThresholdBLSPairedHost.machine (ThresholdBLSPrivateMachine.machine I (procs p (ThresholdBLSInstalled.bound p.P I)) A
    (ThresholdBLSTwistPorts.pointSize p.P) (cap p.P)) (g1Width p.P)
noncomputable def process (I : Machine) (A : Machine 2) (a : F p.P) (H : M → F p.P) (Q : ℕ) (v : W) :=
  A.runWith (ThresholdGSPrivatePorts.respond (procs p (ThresholdBLSInstalled.bound p.P I)) (cap p.P)
    (ThresholdBLSPairedHost.host (BLSForgery.handler p.P code Q (scalar p.P a) (scalar p.P ∘ H)) (g1Width p.P)) v)
    (ThresholdBLSViewPort.result I.time [] v) []
theorem launch (I : Machine) (A : Machine 2) (a : F p.P) (H : M → F p.P) (Q : ℕ) :
    (machine p I A).runWith (BLSForgery.handler p.P code Q (scalar p.P a) (scalar p.P ∘ H)) (p.P.val.g2 a.val) []=
      (I.run (p.P.val.g2 a.val)).bind (process p code I A a H Q) := by
  have width : (p.P.val.g2 a.val).length=ThresholdBLSTwistPorts.pointSize p.P := ThresholdBLSTwistPorts.point_len ..
  rw [machine,ThresholdBLSPairedHost.run,ThresholdBLSPrivateMachine.run _ _ _ _ _ _ _ width];rfl
theorem transcript (I : Machine) (A : Machine 2) (a : F p.P) (H : M → F p.P) (Q : ℕ) (u r : V) (v : W) (hn : n≤p.owners)
    (hr : (order (one n d)).length≤p.rows) (fit : (privateRecord p (one n d) mat u r v).length≤I.time) :
    process p code I A a H Q (privateRecord p (one n d) mat u r v)=A.runWith
      (real p.P code (fun ss : Fin n → W => encodeTuple (List.ofFn ss)) (fun j => mat ⟨j,0⟩ (a,r+a • u)) H Q) v [] := by
  let c := PrimeShamirTapeSchemes.pack (k p.P) (ThresholdBLSEmbedding.slope p.P (ThresholdBLSRosterHandler.capped p (one n d) mat) u)
  let b := PrimeShamirTapeSchemes.pack (k p.P) (ThresholdBLSEmbedding.offset p.P (ThresholdBLSRosterHandler.capped p (one n d) mat) r)
  let header := encodeTuple [c,ThresholdBLSRosterHandler.schedule (one n d)]
  have short (x) (mem : x∈[header,b,v]) : List.length x≤I.time := (Cascade.PacketRoute.field_len _ _ mem).trans fit
  have view := ThresholdBLSViewPort.decode I.time [] header b v (short header (by simp)) (short b (by simp)) (short v (by simp))
  unfold process
  rw [show ThresholdBLSViewPort.result I.time [] (privateRecord p (one n d) mat u r v)=v from view]
  apply congrArg (fun oracle => A.runWith oracle v [])
  funext z log
  exact handler p mat code u r a H hn hr Q _ v (by unfold ThresholdBLSInstalled.bound;omega)
    (fit.trans (by unfold ThresholdBLSInstalled.bound;omega)) z log
end Foundations.ThresholdBLSFlatRosterHost

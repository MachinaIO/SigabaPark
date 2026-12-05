import Definitions.Def_Foundations_ThresholdBLSScheduledReply
import Definitions.Def_Foundations_ThresholdBLSRosterRender

/-! The signing host uses one machine for all owner counts. Its private record holds the
runtime boundary schedule and scalar tapes, including the public-cap padding. -/
namespace Foundations.ThresholdBLSRosterHandler
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSOracle
open ThresholdBLSChoiceKernel (Inputs)
open ThresholdBLSRowTape ThresholdBLSSelection
open PrimeShamirTapeSchemes (pack)
open ThresholdBLSGroupReply (order row)
open ThresholdBLSLocal (cap hash_run)
open ThresholdBLSEmbedding (slope offset)
variable (i : Inputs) {n : ℕ} (counts : Fin n → ℕ)
variable {V : Type} [AddCommGroup V] [Module (F i.P) V] [Fintype V]
variable (mat : ThresholdBLSSelection.Row counts → ThresholdSpanSharing.Form (F i.P) V)
noncomputable def capped (j : Fin i.rows) := ((order counts)[j.val]?).elim 0 mat
def schedule := ThresholdBLSRuntimeGroups.schedule (List.ofFn counts)
noncomputable def privateRecord (u r : V) (v : W) := ThresholdBLSScheduledReply.record
  (pack (k i.P) (slope i.P (capped i counts mat) u)) (pack (k i.P) (offset i.P (capped i counts mat) r)) (schedule counts) v
noncomputable def procs (B : ℕ) : ThresholdGSPrivatePorts.Procs :=
  ![(ThresholdBLSScheduledReply.machine i (4*B+2)).M,ThresholdBLSLocal.hash B]

theorem rejected (u r : V) (v h : W) (B : ℕ) (hr : (encodeTuple [[],h]).length≤B)
    (hp : (privateRecord i counts mat u r v).length≤B) :
    (procs i B 0).run (encodeTuple [encodeTuple [[],h],privateRecord i counts mat u r v])=PMF.pure [] := by
  apply ThresholdBLSScheduledReply.pipeline (flat:=[])
  · unfold privateRecord at hp
    simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at *
    omega
  · exact fun L h1 h2 => ThresholdBLSReply.rejected i.P L h _ _ [] h1 h2
  · simpa [ThresholdBLSRuntimeGroups.payload,ThresholdBLSRuntimeGroups.output] using ThresholdBLSRuntimeGroups.runTape (2*g1Width i.P+1) i.owners i.rows [] []
      (by simp) (by simp) (by simp [ThresholdBLSRuntimeGroups.payload])

theorem accepted (u r : V) (a h : F i.P) (v : W) (B : ℕ) (hn : n ≤ i.owners) (rows : (order counts).length ≤ i.rows)
    (hr : (encodeTuple [sign i.P a h,encode i.P h]).length≤B) (hp : (privateRecord i counts mat u r v).length≤B) :
    (procs i B 0).run (encodeTuple [encodeTuple [sign i.P a h,encode i.P h],privateRecord i counts mat u r v])=
      PMF.pure (ThresholdBLSSelection.grouped counts fun j => sign i.P (mat j (a,r+a • u)) h) := by
  apply ThresholdBLSScheduledReply.pipeline (flat:=encodeTuple (List.ofFn fun j => sign i.P (capped i counts mat j (a,r+a • u)) h))
  · unfold privateRecord at hp
    simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at *
    omega
  · exact fun L h1 h2 => ThresholdBLSReply.accepted i.P (capped i counts mat) u r a h [] L h1 h2
  · have nonempty : sign i.P a h≠[] := by
      intro eq;have h := congrArg List.length eq;simp [sign,g1_len,g1Width,CurvePoint.size] at h
    rw [if_neg nonempty]
    apply ThresholdBLSRosterRender.render counts i.owners (g1Width i.P) hn rows _ _ (fun _ => g1_len ..)
    intro j
    simp [capped,row,List.getElem?_eq_getElem j.isLt,sign]

variable {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
theorem handler (u r : V) (a : F i.P) (H : M → F i.P) (hn : n ≤ i.owners) (rows : (order counts).length ≤ i.rows) (Q B : ℕ) (v : W)
    (hb : cap i.P≤B) (hp : (privateRecord i counts mat u r v).length≤B) (z : Fin 2 × W) (log : List M) :
    ThresholdGSPrivatePorts.respond (procs i B) (cap i.P)
      (ThresholdBLSPairedHost.host (BLSForgery.handler i.P code Q (scalar i.P a) (scalar i.P ∘ H)) (g1Width i.P))
      (privateRecord i counts mat u r v) z log=
    real i.P code (ThresholdBLSSelection.grouped counts) (fun j => mat j (a,r+a • u)) H Q z log := by
  let priv := privateRecord i counts mat u r v
  let L := g1Width i.P
  have sig (m : M) : i.P.val.g1 (a.val*(H m).val%i.P.val.q)=sign i.P a (H m) := by
    simp [sign,encode,ZMod.val_mul,mul_comm]
  have hashword (m : M) : i.P.val.g1 (H m).val=encode i.P (H m) := rfl
  have lens (m : M) : (sign i.P a (H m)).length = L := g1_len ..
  have lenh (m : M) : (encode i.P (H m)).length = L := g1_len ..
  have pair (s h : W) (hs : s.length≤L) (hh : h.length≤L) : (encodeTuple [s,h]).length≤cap i.P := by
    simp [cap,ThresholdBLSPairedHost.cap,GGM.length_encodeTuple',L] at *;omega
  have trunc (s h : W) (hs : s.length≤L) (hh : h.length≤L) :
      (encodeTuple [s,h]).take (cap i.P)=encodeTuple [s,h] := List.take_of_length_le (pair s h hs hh)
  have hg : L≤cap i.P := by simp [cap,L,ThresholdBLSPairedHost.cap];omega
  have denied (h : W) (hh : h.length≤L) :=
    rejected i counts mat u r v h B ((pair [] h (by simp) hh).trans hb) hp
  have admitted (m : M) := accepted i counts mat u r a (H m) v B hn rows
    ((pair _ _ (lens m).le (lenh m).le).trans hb) hp
  have cut_s (m : M) : (sign i.P a (H m)).take (g1Width i.P)=sign i.P a (H m) := List.take_of_length_le (lens m).le
  have cut_h (m : M) : (encode i.P (H m)).take (g1Width i.P)=encode i.P (H m) := List.take_of_length_le (lenh m).le
  have cut_h' (m : M) : (encode i.P (H m)).take (cap i.P)=encode i.P (H m) := List.take_of_length_le ((lenh m).le.trans hg)
  have cut_a (m : M) := trunc _ _ (lens m).le (lenh m).le
  have cut_d (m : M) := trunc [] _ (by simp) (lenh m).le
  have he := hash_run B [] _ (by simp) hp
  have hm' (m : M) := hash_run B _ _ ((lenh m).le.trans (hg.trans hb)) hp
  simp only [procs,Matrix.cons_val_zero] at denied admitted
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

end Foundations.ThresholdBLSRosterHandler

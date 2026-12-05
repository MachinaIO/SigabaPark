import Definitions.Def_Foundations_ThresholdBLSReply
import Definitions.Def_Foundations_ThresholdBLSPairedHost
import Definitions.Def_Foundations_ThresholdGSPrivatePorts

/-! Local row evaluation and hash forwarding agree with the threshold oracle on every
query, including malformed messages and exhausted signing quotas. -/
namespace Foundations.ThresholdBLSLocal
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing GlueP
open ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSEmbedding ThresholdBLSOracle
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ}
abbrev cap := ThresholdBLSPairedHost.cap (g1Width P)

noncomputable def hash (B : ℕ) := parseM [1,2] (.prim (.copy 41 1)) (B+1) (4*B+2)
theorem hash_run (B : ℕ) (x s : W) (hx : x.length≤B) (hs : s.length≤B) :
    (hash B).run (encodeTuple [x,s])=PMF.pure x := by
  rw [hash,run_parseM [1,2] (by unfold Reserved;decide) (.prim (.copy 41 1)) trivial rfl _ _ [x,s] rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  rfl

noncomputable def procs (N B : ℕ) : ThresholdGSPrivatePorts.Procs := ![ThresholdBLSReply.machine P N B,hash B]

variable {R M : Type} [AddCommGroup R] [Module (F P) R] [Fintype R] [Fintype M] [DecidableEq M]
variable (code : M ↪ W) (mat : Fin N → ThresholdSpanSharing.Form (F P) R)
def privateRecord (u r : R) (v : W) :=
  encodeTuple [pack (k P) (slope P mat u),pack (k P) (offset P mat r),v]

theorem handler (u r : R) (a : F P) (H : M → F P) (Q B : ℕ) (v : W)
    (hb : cap P≤B) (hp : (privateRecord P mat u r v).length≤B) (z : Fin 2 × W) (log : List M) :
    ThresholdGSPrivatePorts.respond (procs P N B) (cap P)
      (ThresholdBLSPairedHost.host (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H)) (g1Width P))
      (privateRecord P mat u r v) z log=
    real P code (fun ss => encodeTuple (List.ofFn ss)) (fun j => mat j (a,r+a • u)) H Q z log := by
  let priv := privateRecord P mat u r v
  let L := g1Width P
  have sig (m : M) : P.val.g1 (a.val*(H m).val%P.val.q)=sign P a (H m) := by
    simp [sign,encode,ZMod.val_mul,mul_comm]
  have hashword (m : M) : P.val.g1 (H m).val=encode P (H m) := rfl
  have lens (m : M) : (sign P a (H m)).length = L := g1_len ..
  have lenh (m : M) : (encode P (H m)).length = L := g1_len ..
  have pair (s h : W) (hs : s.length≤L) (hh : h.length≤L) : (encodeTuple [s,h]).length≤cap P := by
    simp [cap,ThresholdBLSPairedHost.cap,GGM.length_encodeTuple',L] at *;omega
  have trunc (s h : W) (hs : s.length≤L) (hh : h.length≤L) :
      (encodeTuple [s,h]).take (cap P)=encodeTuple [s,h] := List.take_of_length_le (pair s h hs hh)
  have hg : L≤cap P := by simp [cap,L,ThresholdBLSPairedHost.cap];omega
  have denied (h : W) (hh : h.length≤L) :=
    ThresholdBLSReply.rejected P (N:=N) B h _ _ v ((pair [] h (by simp) hh).trans hb) hp
  have admitted (m : M) := ThresholdBLSReply.accepted P mat u r a (H m) v B
    ((pair _ _ (lens m).le (lenh m).le).trans hb) hp
  have cut_s (m : M) : (sign P a (H m)).take (g1Width P)=sign P a (H m) := List.take_of_length_le (lens m).le
  have cut_h (m : M) : (encode P (H m)).take (g1Width P)=encode P (H m) := List.take_of_length_le (lenh m).le
  have cut_h' (m : M) : (encode P (H m)).take (cap P)=encode P (H m) := List.take_of_length_le ((lenh m).le.trans hg)
  have cut_a (m : M) := trunc _ _ (lens m).le (lenh m).le
  have cut_d (m : M) := trunc [] _ (by simp) (lenh m).le
  have he := hash_run B [] _ (by simp) hp
  have hm' (m : M) := hash_run B _ _ ((lenh m).le.trans (hg.trans hb)) hp
  simp only [privateRecord] at he hm'
  rcases z with ⟨i,q⟩
  fin_cases i <;> cases hm : decodeBy code q with
  | none =>
    simp [ThresholdGSPrivatePorts.respond,ThresholdBLSPairedHost.host,BLSForgery.handler,real,hm,
      procs,trunc,denied,he,privateRecord,ThresholdBLSLinear.scalar]
  | some m =>
    by_cases quota : log.length<Q <;>
      simp [ThresholdGSPrivatePorts.respond,ThresholdBLSPairedHost.host,BLSForgery.handler,real,hm,quota,
        procs,ThresholdBLSLinear.scalar,Function.comp_def,hashword,sig,cut_s,cut_h,cut_h',cut_a,cut_d,
        hm',denied _ (lenh m).le,admitted,privateRecord]

end Foundations.ThresholdBLSLocal

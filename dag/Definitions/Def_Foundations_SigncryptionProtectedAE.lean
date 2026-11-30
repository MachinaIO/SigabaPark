import Definitions.Def_Foundations_ROMSigncryption
import Definitions.Def_Foundations_AE
import Definitions.Def_Foundations_ThresholdForwardCall
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-! # The protected sender-to-receiver channels after DH key replacement

Boneh–Shoup Theorems 13.10 and 13.11. Once the target pair uses its independently
sampled AE key, its encryption and decryption calls can be delegated verbatim to
the two AE challenger channels. Signcryption records issued ciphertexts in
chronological order, while the AE game prepends them. This module proves exact
transcript simulation for every adaptive client of the protected channels, including
one-challenge enforcement, rejected replay and malformed requests. The six-tape
forwarding routine retains the continuation used by the other signcryption channels. -/
namespace Foundations.SigncryptionProtectedAE
open SigabaNeo Cslib ROM
abbrev Log := List Word

noncomputable def protectedCI (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (k : Word)
    (q : Fin 1 × Word) (l : Log) : PMF (Word × Log) :=
  if Cipher.IsMsg p q.2 then (AE.enc p E k q.2).map fun c => (c,l++[c]) else PMF.pure ([],l)

noncomputable def protectedCCA (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool)
    (k : Word) (q : Fin 2 × Word) (l : Log) : PMF (Word × Log) :=
  if q.1=0 then
    if single=true ∧ l≠[] then PMF.pure ([],l) else
      match CPACipher.lorPair p bit q.2 with
      | some m => (AE.enc p E k m).map fun c => (c,l++[c])
      | none => PMF.pure ([],l)
  else if q.2∈l then PMF.pure ([],l)
    else (AE.dec p E k q.2).map fun d => (AE.decAnswerIn p d,l)

theorem ciStep (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (k : Word)
    (q : Fin 1 × Word) (l : Log) :
    (protectedCI p E k q l).map (Prod.map id List.reverse) = AE.ciOracle p E k q l.reverse := by
  by_cases hm : Cipher.IsMsg p q.2 <;>
    simp [protectedCI,AE.ciOracle,hm,PMF.map_comp,Function.comp_def]

theorem ccaStep (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool) (k : Word)
    (q : Fin 2 × Word) (l : Log) :
    (protectedCCA p E single bit k q l).map (Prod.map id List.reverse) =
      AE.ccaOracle p E single bit k q l.reverse := by
  by_cases op : q.1 = 0
  · by_cases used : single = true ∧ l ≠ []
    · have rev : single = true ∧ l.reverse ≠ [] := by simpa using used
      simp [protectedCCA,AE.ccaOracle,op,used,rev]
    · have rev : ¬(single = true ∧ l.reverse ≠ []) := by simpa using used
      cases pair : CPACipher.lorPair p bit q.2 <;>
        simp [protectedCCA,AE.ccaOracle,op,used,rev,pair,PMF.map_comp,Function.comp_def]
  · by_cases replay : q.2 ∈ l <;>
      simp [protectedCCA,AE.ccaOracle,op,replay,PMF.map_comp,Function.comp_def]

noncomputable def ciGame (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (A : Machine 1) :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (protectedCI p E k) (Cipher.paramsWord p) []).bind fun r =>
      if r.1∈r.2 then PMF.pure false else (AE.dec p E k r.1).map fun d => decide (AE.AcceptsMsg p d)

noncomputable def ccaGame (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool)
    (A : Machine 2) :=
  (uniformWord p.keyLen).bind fun k => A.runWith (protectedCCA p E single bit k) (Cipher.paramsWord p) []

theorem ciLaw (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (A : Machine 1) :
    ciGame p E A = AE.ciExp p E A := by
  unfold ciGame AE.ciExp
  apply congrArg (PMF.bind _)
  funext k
  have eq := ProbOracleComp.runWith_map_state _ _ List.reverse (ciStep p E k)
    (A.machine.runOracle A.time (Cipher.paramsWord p)) []
  change (A.runWith (protectedCI p E k) _ []).map _ = A.runWith (AE.ciOracle p E k) _ [] at eq
  rw [←eq,PMF.bind_map]
  simp [Function.comp_def]

theorem ccaLaw (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool) (A : Machine 2) :
    (ccaGame p E single bit A).map (Prod.map id List.reverse) = AE.ccaExp p E single bit A := by
  unfold ccaGame AE.ccaExp
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext k
  exact ProbOracleComp.runWith_map_state _ _ List.reverse (ccaStep p E single bit k)
    (A.machine.runOracle A.time (Cipher.paramsWord p)) []

theorem outputLaw (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool) (A : Machine 2) :
    outputsOne (ccaGame p E single bit A) = outputsOne (AE.ccaExp p E single bit A) := by
  rw [← ccaLaw,outputsOne,outputsOne,prob,prob,PMF.toOuterMeasure_map_apply]
  rfl

def replyCap (E : SigabaNeo.Impl AE.sig) := (E.machine AE.Alg.enc).time + (E.machine AE.Alg.dec).time + 1

theorem cipherLen (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (k m c : Word)
    (hc : c ∈ (AE.enc p E k m).support) : c.length ≤ replyCap E := by
  unfold AE.enc out1 SigabaNeo.Impl.run at hc
  rw [PMF.map_comp,PMF.mem_support_map_iff] at hc
  obtain ⟨w,hw,rfl⟩ := hc
  have hs := MLoop.length_le_time_of_mem_run _ _ _ hw
  exact (SchnorrID.length_getD_decodeTuple_le _ _ w).trans (by unfold replyCap; omega)

theorem plainLen (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (k c : Word)
    (d : Word × Word) (hd : d∈(AE.dec p E k c).support) : (AE.decAnswerIn p d).length ≤ replyCap E := by
  unfold AE.dec out2 SigabaNeo.Impl.run at hd
  rw [PMF.map_comp,PMF.mem_support_map_iff] at hd
  obtain ⟨w,hw,rfl⟩ := hd
  have hs := MLoop.length_le_time_of_mem_run _ _ _ hw
  have len := SchnorrID.length_getD_decodeTuple_le (AE.sig AE.Alg.dec).outputs.length 1 w
  rw [List.getD_eq_getElem?_getD] at len
  unfold AE.decAnswerIn
  split <;> simp [replyCap,Function.comp_def] <;> omega

theorem hostLen (p : Cipher.Params) (E : SigabaNeo.Impl AE.sig) (single bit : Bool) (k : Word)
    (q : Fin 2 × Word) (l : Log) (r : Word × Log) (hr : r∈(AE.ccaOracle p E single bit k q l).support) :
    r.1.length ≤ replyCap E := by
  unfold AE.ccaOracle at hr
  split at hr
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; simp [hr]
    · split at hr
      · obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        exact cipherLen _ _ _ _ _ hc
      · rw [PMF.mem_support_pure_iff] at hr; simp [hr]
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; simp [hr]
    · obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact plainLen _ _ _ _ _ hd

end Foundations.SigncryptionProtectedAE

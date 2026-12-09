import Definitions.Def_Foundations_ThresholdSigVariants
import Definitions.Def_Foundations_ThresholdSetupGame
import Definitions.Def_Foundations_Impl_GenericThresholdDec_MachineBounds
import Definitions.Def_Foundations_Impl_GenericThresholdSig_ForgeryExtraction

/-! Public tracing for the independent-key threshold signature. On a valid bounded
signature the tape returns the actual encoded signer list. A traced victim supplies its
own verifying ordinary signature, even when every other signing key is compromised. -/
namespace Foundations.ThresholdAccountTrace
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM Threshold
open GenericThresholdSig (Word ok valid bad signature)
open GenericThresholdSig.SecurityTrace (rows extract rows_valid)
def core (B : ℕ) : Prog 42 := rdL 3 39 (B+1) [41]
noncomputable def machine (B : ℕ) := parseM [1,2,3] (core B) (B+1) (6*B+3)

theorem tape (B : ℕ) (pk m : Word) (J : Finset ℕ) (ws : List Word)
    (hp : pk.length≤B) (hm : m.length≤B) (hs : (signature J ws).length≤B) :
    ThresholdSigVariants.traced (machine B) pk m (signature J ws) = PMF.pure (some J) := by
  have hJ : (encFinset J).length≤B := by
    simp [signature,encodeTuple_cons,encodeTuple_nil] at hs;omega
  unfold ThresholdSigVariants.traced machine core
  rw [run_parseM _ (by unfold Reserved;decide) _ (lf_rdL ..) (cf_rdL ..) _ _ _ rfl
    (by intro w h;simp at h;rcases h with rfl|rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  rw [run_rdL (by decide : (3:Fin 42)≠39) _ [41] [encFinset J] (frame (encodeTuple ws)) _
    rfl (by decide) (by decide) (by simp;omega) (by simp [ld,updApp,signature,encodeTuple_cons,encodeTuple_nil])
    (by simp [ld,updApp])]
  simp [ld,updApp,(ThresholdSetupPort.decode_set_iff (encFinset J) J).mpr rfl]

theorem resources (B : ℕ) : (machine B).Deterministic ∧ (machine B).cost≤KM*(100*(B+1))^2 := by
  refine ⟨GenericThresholdDec.MachineBounds.det_parse _ _ (cf_rdL ..) _ _,?_⟩
  apply (cost_parseM_le [1,2,3] (lf_rdL ..) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [pcount_rdL];omega

theorem member (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B j : ℕ) (pk m : Word) (J : Finset ℕ) (ws : List Word)
    (hj : IsIndexSet p.n p.t J) (len : ws.length=p.t) (width : ∀ w∈ws,w.length≤B)
    (hv : bad b S p.n pk m J ws=∅) (mem : j∈J) :
    ∃ v,extract p.n p.t B j (signature J ws)=some v ∧ ok b S (share p.n pk j) m v := by
  let zs := (J.sort (· ≤ ·)).zip ws
  have hz : ∃ z ∈ zs, z.1=j := by
    have hm : j ∈ J.sort (· ≤ ·) := by simpa using mem
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    have hi' : i < ws.length := by simpa [len,← hj.2] using hi
    have hs : i < zs.length := by simp only [zs,List.length_zip,lt_min_iff];exact ⟨hi,hi'⟩
    exact ⟨zs[i],List.getElem_mem _,by simpa [zs,List.getElem_zip] using he⟩
  let f := fun z : ℕ × Word => z.1 == j
  cases hf : zs.find? f with
  | none =>
    obtain ⟨z,hz,he⟩ := hz
    exact False.elim ((List.find?_eq_none.mp hf) z hz (by simp [f,he]))
  | some z =>
    have hp : z.1=j := by simpa [f] using List.find?_some hf
    have hz := List.mem_of_find?_eq_some hf
    refine ⟨z.2,?_,?_⟩
    · rw [extract,rows_valid _ _ _ _ _ hj len width];change (zs.find? f).map Prod.snd = _;rw [hf];rfl
    · by_contra h
      have hbad : j∈bad b S p.n pk m J ws := Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hz,by simpa [hp] using h⟩),hp⟩
      simp [hv] at hbad

theorem victim (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B C j : ℕ) (pk m z : Word) (hp : pk.length≤C) (hm : m.length≤C) (hz : z.length≤C)
    (validSig : valid b S p.n p.t B pk m z) (J : Finset ℕ)
    (tr : some J∈(ThresholdSigVariants.traced (machine C) pk m z).support) (hj : j∈J) :
    ∃ v,extract p.n p.t B j z=some v ∧ ok b S (share p.n pk j) m v := by
  obtain ⟨L,ws,hL,len,hw,rfl,hv⟩ := validSig
  rw [tape C pk m L ws hp hm hz] at tr
  obtain rfl : J=L := Option.some.inj ((PMF.mem_support_pure_iff ..).mp tr)
  exact member p b S B j pk m J ws hL len hw hv hj

end Foundations.ThresholdAccountTrace

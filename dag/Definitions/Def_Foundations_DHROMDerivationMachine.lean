import Definitions.Def_Foundations_DHROMHashCall

/-! # Native static and forward-secure DH signcryption derivations
The static and ephemeral powers are computed in sequence. Their words enter
one framed KDF query with the public keys and selected identities in the
book's order. The external channel is the original private ROM. -/
namespace Foundations.DHROMDerivationMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM DLog GGMHM GlueP ElGamalM
def wrap (D : ℕ) : Prog 42 := frmL 10 D [3,4,5,6,7,8] ⨾ frmL 41 (12*D+6) [1,2,10]
noncomputable def repack (D : ℕ) := parseM [1,2,3,4,5,6,7,8] (wrap D) (D+1) (16*D+8)
theorem repacked (D : ℕ) (a b c d e f g h : Word) (sz : ∀ z∈[a,b,c,d,e,f,g,h],z.length≤D) :
    (repack D).run (encodeTuple [a,b,c,d,e,f,g,h]) = PMF.pure (encodeTuple [a,b,encodeTuple [c,d,e,f,g,h]]) := by
  have ha := sz a (by simp);have hb := sz b (by simp);have hc := sz c (by simp);have hd := sz d (by simp)
  have he := sz e (by simp);have hf := sz f (by simp);have hg := sz g (by simp);have hh := sz h (by simp)
  rw [repack,run_parseM _ (by unfold Reserved;decide) _ (show (wrap D).LoopFree from ⟨lf_frmL ..,lf_frmL ..⟩)
    (show (wrap D).CoinFree from Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩) _ _ _ rfl
    (fun z hz => Nat.lt_succ_of_le (sz z hz)) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [wrap,run_seq]
  rw [run_frmL_full 10 D [3,4,5,6,7,8] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>simp [ld,updApp] <;>omega)]
  rw [run_frmL 41 _ [1,2,10] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl <;>simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;>omega)]
  simp [ld,updApp,clrL]

noncomputable def forward (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) :=
  let D := DHROMPowerPacket.bound P p t B
  (DHROMPowerPacket.machine P p t B 5).andThenLin
    ((repack D).andThenLin (DHROMPowerPacket.machine P p t (24*D+24) 1))

theorem forwardLaw (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) (sk pk a b u v pub S R : Word)
    (hp : (KeyExchange.paramsWord p).length≤B) (hsk : sk.length≤B) (hpk : pk.length≤B)
    (ctx : (encodeTuple [a,b,pub,u,v,S,R]).length≤B) :
    (forward P p t B).run (encodeTuple [sk,pk,encodeTuple [a,b,pub,u,v,S,R]]) =
      (DHSigncryptionDerive.power P p t sk pk).bind fun w =>
        (DHSigncryptionDerive.power P p t a b).map fun z => DHSigncryptionROM.coordinate (some (pub,z)) u v w S R := by
  let D := DHROMPowerPacket.bound P p t B
  have dB : B≤D := by dsimp [D,DHROMPowerPacket.bound];omega
  have sz (x : Word) (hx : x∈[a,b,pub,u,v,S,R]) := (SchnorrID.length_le_encodeTuple_of_mem hx).trans ctx
  have ha := sz a (by simp);have hb := sz b (by simp);have hc := sz pub (by simp)
  have hu := sz u (by simp);have hv := sz v (by simp);have hS := sz S (by simp);have hR := sz R (by simp)
  have first := DHROMPowerPacket.run P p t B sk pk [a,b,pub,u,v] [S,R] hp hsk hpk ctx
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at first
  rw [forward,Machine.run_andThenLin,first,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have len : w.length≤D := by
    rw [←DHROMPowerPacket.evaluated] at hw
    have := MLoop.length_le_time_of_mem_run _ _ _ hw
    dsimp [D,DHROMPowerPacket.bound];omega
  have second := DHROMPowerPacket.run P p t (24*D+24) a b [pub] [u,v,w,S,R] (by omega) (by omega) (by omega)
      (by simp [GGM.length_encodeTuple'];omega)
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at second
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,repacked D a b pub u v w S R (by
    intro z hz;simp at hz;rcases hz with h|h|h|h|h|h|h|h <;>rw [h] <;>omega),PMF.pure_bind,second]
  rfl

noncomputable def staticCall (h : ROM.Params) (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) :=
  DHROMHashCall.machine h (DHROMPowerPacket.machine P p t B 2)
noncomputable def forwardCall (h : ROM.Params) (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) :=
  DHROMHashCall.machine h (forward P p t B)
theorem staticRun (h : ROM.Params) (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ) (sk pk u v S R : Word)
    (hp : (KeyExchange.paramsWord p).length≤B) (hsk : sk.length≤B) (hpk : pk.length≤B)
    (ctx : (encodeTuple [u,v,S,R]).length≤B) (s : State) (good : ROMHashImpl.Sized h s) :
    (staticCall h P p t B).runWith (fun q => ROM.hash h false q.2) (encodeTuple [sk,pk,encodeTuple [u,v,S,R]]) s =
      (DHSigncryptionDerive.power P p t sk pk).bind fun w => ROM.hash h false (DHSigncryptionROM.coordinate none u v w S R) s := by
  have first := DHROMPowerPacket.run P p t B sk pk [u,v] [S,R] hp hsk hpk ctx
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at first
  rw [staticCall,DHROMHashCall.run _ _ _ _ good,first,PMF.bind_map]
  rfl
theorem forwardRun (h : ROM.Params) (P : ZpParams) (p : KeyExchange.Params) (t B : ℕ)
    (sk pk a b u v pub S R : Word) (hp : (KeyExchange.paramsWord p).length≤B) (hsk : sk.length≤B) (hpk : pk.length≤B)
    (ctx : (encodeTuple [a,b,pub,u,v,S,R]).length≤B) (s : State) (good : ROMHashImpl.Sized h s) :
    (forwardCall h P p t B).runWith (fun q => ROM.hash h false q.2)
      (encodeTuple [sk,pk,encodeTuple [a,b,pub,u,v,S,R]]) s =
      (DHSigncryptionDerive.power P p t sk pk).bind fun w => (DHSigncryptionDerive.power P p t a b).bind fun z =>
        ROM.hash h false (DHSigncryptionROM.coordinate (some (pub,z)) u v w S R) s := by
  rw [forwardCall,DHROMHashCall.run _ _ _ _ good,forwardLaw _ _ _ _ _ _ _ _ _ _ _ _ _ hp hsk hpk ctx,PMF.bind_bind]
  simp [PMF.bind_map,Function.comp_def]
end Foundations.DHROMDerivationMachine

import Definitions.Def_Foundations_SaltedPostChannel
import Definitions.Def_Foundations_SigChallengeIDBootstrap

/-! # Running the public verifier on the installed key and the submitted pair -/
namespace Foundations.SigChallengeIDPublicPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP MRoutine HashSignS EtMM EtMR ElGamalM SchnorrIDR
open SigChallengeIDControlPorts (W)
open MultiTapeTM (frame)

def into (T : ℕ) : Prog 42 := .prim (.copy 40 2) ⨾ appendP 40 39 T
def fromOut : Prog 42 := NumberKit.emitW 3 (frame [true]) ⨾ .prim (.eq 41 3 1) ⨾ keepP [1,2]
def answer (w : W) : W := [decide (w=frame [true])]
def staged (st q : W) := Function.update (lv [] st) 40 (st++q)

theorem prep (T : ℕ) (q st : W) (hq : q.length≤T) : (into T).run (HashSignS.v0 T q st)=staged st q := by
  simp only [into,run_seq,run_prim,Prim.apply,run_appendP (by decide : (40:Fin 42)≠39)]
  funext i;fin_cases i <;> simp [HashSignS.v0,lv,staged,hq,List.take_of_length_le hq,List.take_of_length_le (by omega : q.length≤T+1)]

theorem post (q st w : W) : fromOut.run (Function.update (staged st q) 41 w)=lv (answer w) st := by
  simp only [fromOut,run_seq,run_prim,Prim.apply,NumberKit.run_emitW]
  apply keep_eq
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp [staged,lv,answer] <;> rfl
  · intro i hi;simp [lv] at *;grind

theorem accepts (w : W) : answer w=encBit (StreamCipher.dec1 w==encBit true) := by
  have iff : w=frame [true] ↔ StreamCipher.dec1 w=[true] := by
    constructor
    · rintro rfl
      change (decodeTuple 1 (encodeTuple [[true]])).getD 0 []=[true]
      rw [show 1=([[true]] : List W).length from rfl,decodeTuple_encodeTuple];rfl
    · intro h
      simpa [h] using StreamCipher.frame_dec1 w (by rw [h];simp)
  simp only [answer,encBit,Bool.beq_eq_decide_eq,iff]

def space (T K N : ℕ) := T+K+N+3
noncomputable def routine (M : Machine) (T K : ℕ) :=
  gR M M le_rfl T 0 (into T) fromOut (.nop 2) (space T K M.time) 0

theorem runs {U : Type} (O : Fin 1 × W → StateT U PMF W) (M : Machine) (T K : ℕ)
    (q st : W) (hq : q.length≤T) (hs : st.length≤K) :
    Relay.FwdRuns O (routine M T K) (Inline.layout q [] st) (fun u =>
      (M.run (st++q)).map fun w => (Inline.layout q (answer w) st,u)) := by
  let B := space T K M.time
  have hyp : GHyp M T 0 B 0 (into T) fromOut (.nop 2) (fun x s => x.length≤T ∧ s.length≤K) := by
    have ap := coinFree_appendP (40:Fin 42) 39 T
    have em := NumberKit.coinFree_emitW (3:Fin 42) (frame [true])
    have keep := cf_keepP ([1,2]:List (Fin 42))
    refine ⟨⟨trivial,loopFree_appendP ..⟩,?_,⟨DHM.lf_emitW ..,trivial,lf_keepP _⟩,?_,trivial,rfl,by dsimp [B,space];omega,?_,?_,?_⟩
    · simp only [CoinFree] at *;simp [into,coinFreeB,ap]
    · simp only [CoinFree] at *;simp only [fromOut,coinFreeB,em,keep,Bool.true_and]
    · intro b s h;dsimp [B,space];omega
    · intro b s h;rw [v1,prep _ _ _ h.1]
      refine ⟨fun i => ?_,rfl⟩
      by_cases he : i=40
      · subst i;simp [staged,ℓB,B,space];omega
      · simp [staged,he,lv,ℓB];split_ifs <;> simp_all [B,space] <;> omega
    · intro b s h w hw;rw [v3,v1,prep _ _ _ h.1,post]
      exact ⟨fits_lv (by simp [answer,B,space]) (by dsimp [B,space];omega),rfl,rfl,fun hn => (hn rfl).elim⟩
  rw [layout_G]
  convert fwdRuns_gR (Mc:=M) (h:=le_rfl) O hyp q st ⟨hq,hs⟩ using 1 <;> try rfl
  funext u
  simp only [gLaw,v3,v1,prep _ _ _ hq,post]
  change (M.run (st++q)).map _ = (M.run (st++q)).bind _
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w _;simp [Function.comp_def,layout_G,lv]

end Foundations.SigChallengeIDPublicPort

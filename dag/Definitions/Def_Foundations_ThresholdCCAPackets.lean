import Definitions.Def_Foundations_ThresholdPacketWiring

/-! # Framing requests, continuation state, local ciphertexts and challenge records -/
namespace Foundations.ThresholdCCAPackets
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open ThresholdPacketWiring (Wire Reg)
open GenericThresholdSig (Word)
inductive Form | request | ciphers | commit | replace | record | swap | openCommit deriving DecidableEq

def regs : Form → List Reg
  | .request => [1,2,3,4,5]
  | .ciphers => [1,2,3,4,5,6]
  | .commit => [1,2,3,4]
  | .replace => [1,2,3,4]
  | .record => [1,2,3]
  | .openCommit => [1,2,3,4]
  | .swap => [1,2]

def wires : Form → List Wire
  | .request => [⟨11,[4,1]⟩,⟨41,[11,1,2,3,4,5]⟩]
  | .ciphers => [⟨11,[4,2]⟩,⟨12,[11,3,5]⟩,⟨41,[12,1,5,6]⟩]
  | .commit => [⟨11,[1,3,4]⟩,⟨41,[2,11]⟩]
  | .replace => [⟨11,[1,2]⟩,⟨41,[11,3,4]⟩]
  | .record => [⟨11,[3,2]⟩,⟨41,[11,1]⟩]
  | .openCommit => [⟨11,[3,1,4]⟩,⟨41,[2,11]⟩]
  | .swap => [⟨41,[2,1]⟩]

def input (a b c d e f : Word) : Form → List Word
  | .request => [a,b,c,d,e]
  | .ciphers => [a,b,c,d,e,f]
  | .commit => [a,b,c,d]
  | .replace => [a,b,c,d]
  | .record => [a,b,c]
  | .openCommit => [a,b,c,d]
  | .swap => [a,b]

def output (a b c d e f : Word) : Form → Word
  | .request => (encodeTuple [(encodeTuple [d,a]),a,b,c,d,e])
  | .ciphers => (encodeTuple [(encodeTuple [(encodeTuple [d,b]),c,e]),a,e,f])
  | .commit => (encodeTuple [b,(encodeTuple [a,c,d])])
  | .replace => (encodeTuple [(encodeTuple [a,b]),c,d])
  | .record => (encodeTuple [(encodeTuple [c,b]),a])
  | .openCommit => encodeTuple [b,encodeTuple [c,a,d]]
  | .swap => (encodeTuple [b,a])

noncomputable def machine (B : ℕ) (f : Form) := parseM (regs f) (ThresholdPacketWiring.code (100*(B+1)) (wires f))
  (B+1) (12*(B+1))

theorem law (B : ℕ) (form : Form) (a b c d e f : Word)
    (ha : a.length≤B) (hb : b.length≤B) (hc : c.length≤B) (hd : d.length≤B) (he : e.length≤B) (hf : f.length≤B) :
    (machine B form).run (encodeTuple (input a b c d e f form))=PMF.pure (output a b c d e f form) := by
  obtain ⟨lf,cf,_⟩ := ThresholdPacketWiring.shape (100*(B+1)) (wires form)
  rw [machine,run_parseM _ (by cases form <;> unfold regs Reserved <;> decide) _ lf cf _ _ _ (by cases form <;> rfl)
    (by cases form <;> intro w hw <;> simp [input] at hw <;> aesop)
    (by cases form <;> simp [input,GGM.length_encodeTuple'] <;> omega)]
  rw [ThresholdPacketWiring.run_code _ _ _ (by cases form <;> simp [wires,ThresholdPacketWiring.Safe]) (by cases form <;> rfl)]
  · cases form <;> rfl
  · cases form <;>
      simp [wires,regs,input,ThresholdPacketWiring.Fits,ThresholdPacketWiring.assign,ld,updApp,
        GGM.length_encodeTuple'] <;> intros <;> omega

theorem cost (B : ℕ) (f : Form) : (machine B f).cost≤KM*(100000*(B+1))^2 := by
  apply (cost_parseM_le (regs f) (ThresholdPacketWiring.shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [(ThresholdPacketWiring.shape ..).2.2]
  cases f <;> simp [wires,regs,ThresholdPacketWiring.count] <;> omega

end Foundations.ThresholdCCAPackets

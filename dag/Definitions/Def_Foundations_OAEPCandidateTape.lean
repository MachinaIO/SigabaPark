import Definitions.Def_Foundations_OAEPTranscriptInverse
import Definitions.Def_Foundations_HybridROMDomainMachine

/-! # Native construction of a padded preimage candidate
Input frames hold a seed, the second-mask address and its raw oracle reply.
The clock bound covers the entire input frame. Both formats preserve their
wire order, including the eight zero bits in guarded OAEP. -/
namespace Foundations.OAEPCandidateTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ROM

def layout (guarded : Bool) (n : ℕ) : Prog 42 :=
  if guarded then
    putW 41 (List.replicate 8 false) ⨾ mvL 41 1 n ⨾ mvL 41 2 n
  else .prim (.copy 41 2) ⨾ mvL 41 1 n

def code (g : Bool) (n : ℕ) : Prog 42 := .prim (.carry OTP.xorOp 1 3) ⨾ layout g n

theorem flags (g : Bool) (n : ℕ) : (code g n).LoopFree ∧ (code g n).CoinFree := by
  cases g
  · exact ⟨⟨trivial,trivial,lf_mvL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,cf_mvL ..⟩⟩⟩
  · exact ⟨⟨trivial,loopFree_putW ..,lf_mvL ..,lf_mvL ..⟩,Bool.and_eq_true_iff.mpr
      ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_mvL ..,cf_mvL ..⟩⟩⟩⟩

noncomputable def machine (g : Bool) (n : ℕ) := parseM [1,2,3] (code g n) (n+1) n

def join (g : Bool) (s t : Word) :=
  if g then OAEPTranscriptInverse.oaep t.length s.length s t else OAEPTranscriptInverse.plus s t

theorem run_machine (g : Bool) (n : ℕ) (r s raw : Word) (cap : (encodeTuple [r,s,raw]).length≤n) :
    (machine g n).run (encodeTuple [r,s,raw])=PMF.pure (join g s (OTP.xorWord r raw)) := by
  have len := cap
  rw [PRFMAC.length_three] at len
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> omega) cap]
  cases g <;> simp [code,layout,run_seq,run_prim,Prim.apply,run_putW,
    run_mvL (by decide : (41 : Fin 42)≠1),run_mvL (by decide : (41 : Fin 42)≠2),
    ld,updApp,join,OAEPTranscriptInverse.oaep,OAEPTranscriptInverse.plus,OAEPData.word,
    OTP.xorWord,List.take_of_length_le (show s.length≤n by omega),
    List.take_of_length_le (show (carryOp OTP.xorOp r raw).2.length≤n by rw [length_carryOp];omega)]

theorem uniform : ∃ K d : ℕ,∀ g n,(machine g n).cost≤K*(n+1)^d := by
  refine ⟨KM*100^2,2,?_⟩
  intro g n
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  rw [mul_assoc,←mul_pow]
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  cases g <;> simp [code,layout,pcount,pcount_putW,pcount_mvL] <;> omega

end Foundations.OAEPCandidateTape

import Definitions.Def_Foundations_ParallelLiveOffset
import Definitions.Def_Foundations_GuardedStateRelay

/-! Retain the sampled session word across every call to the masked-address evaluator. -/
namespace Foundations.ParallelLivePacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM EtMR
abbrev W := List Bool
def prep (C : ℕ) : Prog 42 := .prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ appendP 1 3 C ⨾ frmL 41 (2*C+1) [1,2]
noncomputable def before (C : ℕ) := parseM [1,2] (prep C) (C+1) (4*C+2)
def pack (S C : ℕ) : Prog 42 := frmL 3 C [1] ⨾ NumberKit.emitW 3 (List.replicate S true) ⨾ frmL 41 (2*C+S+1) [3,2]
noncomputable def after (S C : ℕ) := parseM [1,2] (pack S C) (C+1) (4*C+2)
theorem first (C : ℕ) (q l : W) (hq : q.length≤C) (hl : l.length≤C) :
    (before C).run (encodeTuple [q,l])=PMF.pure (encodeTuple [q++l.tail,l]) := by
  have cf : (prep C).CoinFree := cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (coinFree_appendP ..) (cf_frmL ..)))
  rw [before,run_parseM _ (by unfold Reserved;decide) _ (show (prep C).LoopFree from ⟨trivial,trivial,loopFree_appendP ..,lf_frmL ..⟩)
    cf _ _ _ rfl (by intro u hu;simp at hu;rcases hu with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  have ht : l.tail.length≤C := by cases l <;> simp_all <;> omega
  simp only [prep,run_seq,run_prim,run_appendP (by decide : (1:Fin 42)≠3)]
  rw [run_frmL 41 _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;>
    simp [ld,updApp,Prim.apply,List.take_of_length_le ht] <;> omega)]
  simp [ld,updApp,Prim.apply,List.take_of_length_le ht]
theorem last (S C : ℕ) (x l : W) (hx : x.length≤C) (hl : l.length≤C) :
    (after S C).run (encodeTuple [x,l])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,l]) := by
  have cf : (pack S C).CoinFree := cf_seq2 (cf_frmL ..) (cf_seq2 (NumberKit.coinFree_emitW ..) (cf_frmL ..))
  rw [after,run_parseM _ (by unfold Reserved;decide) _ (show (pack S C).LoopFree from ⟨lf_frmL ..,DHM.lf_emitW ..,lf_frmL ..⟩)
    cf _ _ _ rfl (by intro u hu;simp at hu;rcases hu with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  simp only [pack,run_seq]
  rw [run_frmL_full 3 C [1] _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa [ld,updApp] using hx),
    NumberKit.run_emitW,run_frmL 41 _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;>
    simp [clrL,ld,updApp,encodeTuple_single,Prog.length_frame] <;> omega)]
  simp [ld,updApp,clrL,encodeTuple_single,NMAC.ComparePhase.request]

noncomputable def packet (M : Machine) (S C : ℕ) :=
  Carry.carry (before C) M (after S (C+M.time)) (8*C+8)
theorem law (M : Machine) (S C : ℕ) (q l x : W) (hq : q.length≤C) (hl : l.length≤C)
    (he : M.run (q++l.tail)=PMF.pure x) :
    (packet M S C).run (encodeTuple [q,l])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,l]) := by
  have hx := MLoop.length_le_time_of_mem_run M (q++l.tail) x (by rw [he];simp)
  have ht : l.tail.length≤C := by cases l <;> simp_all <;> omega
  rw [packet,Carry.run_carry_tuple _ _ _ _ _ _ _ (first C q l hq hl)
    (by simp [GGM.length_encodeTuple'];omega),he,PMF.pure_bind,last S _ _ _ (by omega) (by omega)]
end Foundations.ParallelLivePacket

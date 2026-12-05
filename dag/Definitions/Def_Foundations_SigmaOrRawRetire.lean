import Definitions.Def_Foundations_SigmaOrRawAnswerWires

namespace Foundations.SigmaOrRawRetire
open SigabaNeo SigabaNeo.Tape.Prog Cslib IDHostCircuit ShamirRoot SigmaActiveFiveGame
open SigmaOrRawIndex (Args domain)
open SigmaOrRawAnswerTerms
abbrev Word := List Bool
def result (N T : ℕ) (ix bank : Word) :=
  SigabaNeo.Tape.Prog.run (IDSlotWrite.code N T) (GlueP.ld [1,2,3] [ix,bank,[]]) 41
theorem write (N T : ℕ) (ix bank : Word) (fit : (encodeTuple [ix,bank,[]]).length≤N) :
    (IDSlotWrite.stage N T).M.run (encodeTuple [ix,bank,[]]) = PMF.pure (result N T ix bank) := by
  have a := (Cascade.PacketRoute.field_len [ix,bank,[]] ix (by simp)).trans fit
  have b := (Cascade.PacketRoute.field_len [ix,bank,[]] bank (by simp)).trans fit
  apply GlueP.run_parseM _ (by unfold GlueP.Reserved;decide) _ (IDSlotWrite.shape ..).1 (IDSlotWrite.shape ..).2 _ _ _ rfl
  · intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> simp_all <;> omega
  · omega
theorem live (N T j : ℕ) (s : Bank) (hj : j≤T) (hl : j<s.length)
    (h : (encodeTuple [unary j,pack s,[]]).length≤N) :
    result N T (unary j) (pack s)=pack (s.set j none) := by
  have a := (Cascade.PacketRoute.field_len [unary j,pack s,[]] (unary j) (by simp)).trans h
  have b := (Cascade.PacketRoute.field_len [unary j,pack s,[]] (pack s) (by simp)).trans h
  have l := IDSlotWrite.law N T j (s.map tag) [] hj (by simpa using hl) (by simpa [unary] using a) b (by simp)
  have r := (write N T (unary j) (pack s) h).symm.trans l
  have member : result N T (unary j) (pack s)∈(PMF.pure (result N T (unary j) (pack s))).support := by simp
  rw [r,PMF.mem_support_pure_iff] at member
  simpa [pack,List.map_set,tag] using member
end Foundations.SigmaOrRawRetire

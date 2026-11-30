import Definitions.Def_Foundations_ClockBatch
import Definitions.Def_Foundations_TokenPrediction
/-! Boneh–Shoup §18.5.1. Both adapters operate on the runtime secret, slot, candidate values, token, and bounded stored records. Their bounded parsers and copy costs are included in the verifier cost. -/
namespace Foundations.ClockRouting
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev Word := List Bool
def segment (d κ : ℕ) := 2*d+2*κ+2
def forkP (d κ H : ℕ) : Prog 42 :=
  rdN 1 0 39 (segment d κ+1) ⨾ .prim (.copy 2 1) ⨾ rdN 3 2 39 (d+1) ⨾
    frmN 41 1 (segment d κ) ⨾ mvL 41 3 d ⨾ mvL 41 0 H
def forkCap (d κ H : ℕ) := 2*segment d κ+1+H
noncomputable def fork (d κ H : ℕ) := boundedM (forkP d κ H) (forkCap d κ H)
theorem fork_shape (d κ H : ℕ) : (forkP d κ H).LoopFree ∧ (forkP d κ H).CoinFree := by
  constructor
  · exact ⟨lf_rdN ..,trivial,lf_rdN ..,lf_frmN ..,lf_mvL ..,lf_mvL ..⟩
  · unfold forkP
    repeat' first | exact cf_rdN .. | exact cf_mvL .. | exact cf_frmN .. | rfl | apply SchnorrM.SchnorrImpl.cf_seq
theorem fork_run (slot k tail : Word) (d κ H : ℕ) (hs : slot.length=d) (hk : k.length=κ) (ht : tail.length≤H) :
    (fork d κ H).run (frame (frame slot++frame k) ++ tail)=
      PMF.pure (frame (frame slot++frame k) ++ (slot++tail)) := by
  let body := frame slot++frame k
  have len : body.length=segment d κ := by simp [body,segment,hs,hk];omega
  change (fork d κ H).run (frame body++tail)=_
  rw [fork,run_boundedM _ (fork_shape ..).1 (fork_shape ..).2,List.take_of_length_le (by simp [forkCap,len];omega)]
  rw [forkP,run_seq,run_rdN (show (1:Fin 42)≠0 by decide) (by decide) (by decide) body tail _ _ (by simp [inputStore]) (by simp [inputStore]) (by omega),
    run_seq,run_prim,run_seq,run_rdN (show (3:Fin 42)≠2 by decide) (by decide) (by decide) slot (frame k) _ _ (by simp [Prim.apply,inputStore,body]) (by simp [Prim.apply,inputStore]) (by omega),
    run_seq,run_frmN (show (41:Fin 42)≠1 by decide) _ _ (by simp [Prim.apply,inputStore,len])]
  simp [run_seq,run_mvL (show (41:Fin 42)≠3 by decide),run_mvL (show (41:Fin 42)≠0 by decide),
    Prim.apply,inputStore,List.take_of_length_le ht,List.take_of_length_le hs.le,body,List.append_assoc]

def splitP (d m Y H : ℕ) : Prog 42 :=
  rdN 1 0 39 (2*Y+2) ⨾ rdN 2 1 39 (Y+1) ⨾ mvL 3 0 d ⨾ mvL 4 0 m ⨾
    .prim (.copy 5 3) ⨾ .prim (.copy 6 4) ⨾ putW 7 [false] ⨾ mvL 7 5 d ⨾ mvL 7 6 m ⨾ mvL 7 0 H ⨾
    frmN 41 7 (1+d+m+H) ⨾ mvL 41 2 Y ⨾ mvL 41 3 d ⨾ mvL 41 4 m
def splitCap (d m Y H : ℕ) := 4*Y+3+d+m+H
noncomputable def splitM (d m Y H : ℕ) := boundedM (splitP d m Y H) (splitCap d m Y H)
theorem split_shape (d m Y H : ℕ) : (splitP d m Y H).LoopFree ∧ (splitP d m Y H).CoinFree := by
  constructor
  · exact ⟨lf_rdN ..,lf_rdN ..,lf_mvL ..,lf_mvL ..,trivial,trivial,loopFree_putW ..,lf_mvL ..,lf_mvL ..,lf_mvL ..,lf_frmN ..,lf_mvL ..,lf_mvL ..,lf_mvL ..⟩
  · unfold splitP
    repeat' first | exact cf_rdN .. | exact cf_mvL .. | exact cf_frmN .. | exact coinFree_putW .. | rfl | apply SchnorrM.SchnorrImpl.cf_seq

theorem split_run (slot y v h : Word) (d m Y H : ℕ)
    (hd : slot.length=d) (hm : v.length=m) (hy : y.length=Y) (hh : h.length≤H) :
    (splitM d m Y H).run (frame (frame y) ++ (slot ++ (v ++ h))) =
      PMF.pure (frame (false :: (slot++(v++h))) ++ (y++(slot++v))) := by
  have cap : (false :: (slot++(v++h))).length≤1+d+m+H := by simp [hd,hm];omega
  rw [splitM,run_boundedM _ (split_shape ..).1 (split_shape ..).2,List.take_of_length_le (by simp [splitCap,hd,hm,hy];omega)]
  rw [splitP,run_seq,run_rdN (show (1:Fin 42)≠0 by decide) (by decide) (by decide) (frame y) (slot++(v++h)) _ _
    (by simp [inputStore]) (by simp [inputStore]) (by simp [hy]),
    run_seq,run_rdN (show (2:Fin 42)≠1 by decide) (by decide) (by decide) y [] _ _
      (by simp [inputStore]) (by simp [inputStore]) (by omega)]
  simp only [run_seq,run_prim,Prim.apply,run_putW,run_mvL (show (3:Fin 42)≠0 by decide),
    run_mvL (show (4:Fin 42)≠0 by decide),run_mvL (show (7:Fin 42)≠5 by decide),run_mvL (show (7:Fin 42)≠6 by decide),run_mvL (show (7:Fin 42)≠0 by decide)]
  have cut1 : (slot++(v++h)).take d=slot := by rw [←hd,List.take_left]
  have cut2 : (slot++(v++h)).drop d=v++h := by rw [←hd,List.drop_left]
  have cut3 : (v++h).take m=v := by rw [←hm,List.take_left]
  have cut4 : (v++h).drop m=h := by rw [←hm,List.drop_left]
  simp [inputStore,cut1,cut2,cut3,cut4,List.take_of_length_le hh,List.take_of_length_le hd.le,List.take_of_length_le hm.le,List.append_assoc]
  rw [run_frmN (show (41:Fin 42)≠7 by decide) _ _ (by simpa using cap)]
  simp [run_mvL (show (41:Fin 42)≠2 by decide),run_mvL (show (41:Fin 42)≠3 by decide),run_mvL (show (41:Fin 42)≠4 by decide),
    List.take_of_length_le hy.le,List.take_of_length_le hd.le,List.take_of_length_le hm.le,List.append_assoc]

def forkBound (d κ H : ℕ) := TokenPrediction.wire (forkCap d κ H) (forkP d κ H).pcount
def splitBound (d m Y H : ℕ) := TokenPrediction.wire (splitCap d m Y H) (splitP d m Y H).pcount
theorem fork_cost (d κ H : ℕ) : (fork d κ H).cost≤forkBound d κ H := cost_boundedM_le _ (fork_shape ..).1 _
theorem split_cost (d m Y H : ℕ) : (splitM d m Y H).cost≤splitBound d m Y H := cost_boundedM_le _ (split_shape ..).1 _
end Foundations.ClockRouting

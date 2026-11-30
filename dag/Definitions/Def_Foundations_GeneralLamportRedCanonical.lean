import Definitions.Def_Foundations_GeneralLamportRedTable
import Definitions.Def_Foundations_PKEHeaderAdmission

/-! Canonicalize the two-field output of a native forger. The scanner ranges
over message and signature lengths, never message contents. A candidate outside
this set cannot win, and its replacement is a valid message with an oversized
signature that verification rejects. -/
namespace Foundations.GeneralLamport.Native.Candidate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open MerkleTree.MTP.Pattern PKE.HeaderAdmission
abbrev W := List Bool
def width := RedTable.width
def pats (a : Config) := ((List.range (a.v+1)).filter (fun l => l∈a.q.msgLens)).flatMap fun l =>
  (List.range (width a+1)).map fun s => shape [l,s]
def fitsOut (a : Config) (o : W) := (pats a).any fun pat => fits pat o

theorem iff_valid (a : Config) (o : W) : fitsOut a o=true ↔
    ∃ m s : W,o=encodeTuple [m,s] ∧ Signature.IsMsg a.q m ∧ s.length≤width a := by
  simp only [fitsOut,pats,List.any_eq_true,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨pat,⟨l,⟨hl,hm⟩,s,hs,rfl⟩,hp⟩
    obtain ⟨ws,hws,rfl⟩ := (shape_iff ..).1 hp
    obtain _|⟨m,_|⟨sig,_|⟨_,_⟩⟩⟩ := ws <;> simp at hws
    exact ⟨_,_,rfl,show m.length∈a.q.msgLens from hws.1 ▸ hm,by omega⟩
  · rintro ⟨m,s,rfl,hm,hs⟩
    exact ⟨_,⟨m.length,⟨Nat.lt_succ_of_le (a.bounded _ hm),hm⟩,s.length,Nat.lt_succ_of_le hs,rfl⟩,
      (shape_iff ..).2 ⟨[m,s],rfl,rfl⟩⟩

def badSig (a : Config) := List.replicate (width a+1) false
def fallback (a : Config) := encodeTuple [a.m0,badSig a]
def value (a : Config) (o : W) := if fitsOut a o then o else fallback a
def program (a : Config) : Prog 42 :=
  PKE.HeaderAdmission.scan (pats a) ⨾ .ifBit 22 (.prim (.copy 41 0)) (putW 41 (fallback a))

theorem flags (a : Config) : (program a).LoopFree ∧ (program a).CoinFree :=
  ⟨⟨(scan_flags _).1,trivial,loopFree_putW ..⟩,Bool.and_eq_true_iff.mpr ⟨(scan_flags _).2,
    Bool.and_eq_true_iff.mpr ⟨rfl,coinFree_putW ..⟩⟩⟩

noncomputable def machine (a : Config) (N : ℕ) : ShamirRoot.Stage :=
  ⟨pM (program a) N,_,cost_pM_le _ (flags a).1 N⟩

theorem machine_run (a : Config) (N : ℕ) (o : W) (h : o.length≤N) :
    (machine a N).M.run o=PMF.pure (value a o) := by
  rw [machine,run_pM _ (flags a).1 (flags a).2 _ _ h,program,run_seq,
    scan_law _ _ rfl rfl,run_ifBit]
  have hz : inputStore (0 : Fin 42) o 0=o := rfl
  rw [hz]
  cases he : fitsOut a o <;> unfold fitsOut at he <;>
    simp [he,value,fitsOut,hd,inputStore,run_putW,run_prim,Prim.apply]

theorem bad (a : Config) (ys : List W) (hl : ys.length=a.ids.length) (m : W) :
    ¬ Accepts a.p.outLen a.f (a.targets ys m) (badSig a) := by
  intro h
  have hp := exact_length h
  have hn : (mask (a.P m)).length=ys.length := by simp [mask,hl]
  have hs := VerifyPack.slots _ ys hn
  have ht : (a.targets ys m).length≤a.ids.length := by unfold Config.targets;omega
  have := Nat.mul_le_mul_right (2*a.p.outLen+1) ht
  simp [badSig,width,RedTable.width] at hp;omega

theorem score_invalid (a : Config) (ys : List W) (hy : ys.length=a.ids.length) (o : W) (log : Log)
    (h : fitsOut a o=false) : score a ys (o,log)=false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro hs
  unfold score at hs
  split at hs
  · rename_i m s hd
    obtain ⟨hm,ha,_⟩ := of_decide_eq_true hs
    have ht := exact_length ha
    have hn : (mask (a.P m)).length=ys.length := by simp [mask,hy]
    have hh := VerifyPack.slots _ ys hn
    have hlen : (a.targets ys m).length≤a.ids.length := by unfold Config.targets;omega
    have hwidth : s.length≤width a := ht.le.trans (Nat.mul_le_mul_right _ hlen)
    have yes := (iff_valid a o).mpr ⟨m,s,(Lamport.decodeArgs_spec hd).symm,hm,hwidth⟩
    simp [yes] at h
  · contradiction

theorem score_value (a : Config) (ys : List W) (hy : ys.length=a.ids.length) (o : W) (log : Log) :
    score a ys (value a o,log)= score a ys (o,log) := by
  by_cases h : fitsOut a o=true
  · simp [value,h]
  · rw [score_invalid _ _ hy _ _ (Bool.eq_false_iff.mpr h)]
    rw [value,if_neg h]
    apply score_invalid _ _ hy
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨m,s,he,_,hs⟩ := (iff_valid ..).mp hh
    have heq := encodeTuple_injective he
    change [a.m0,badSig a]=[m,s] at heq
    have he' : badSig a=s := (List.cons.inj (List.cons.inj heq).2).1
    rw [← he'] at hs
    simp [badSig] at hs

theorem valid_value (a : Config) (o : W) : ∃ m s : W,value a o=encodeTuple [m,s] ∧
    Signature.IsMsg a.q m ∧ s.length≤width a+1 := by
  by_cases h : fitsOut a o=true
  · obtain ⟨m,s,ho,hm,hs⟩ := (iff_valid ..).mp h
    exact ⟨m,s,by simpa [value,h] using ho,hm,by omega⟩
  · exact ⟨a.m0,badSig a,by simp [value,h,fallback],a.m0_valid,by simp [badSig]⟩
end Foundations.GeneralLamport.Native.Candidate

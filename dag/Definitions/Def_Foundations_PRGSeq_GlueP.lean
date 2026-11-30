import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_Impl_PRGParallel_SequentialLoopMachines

/-!
# Tape glue for sequential PRG composition

The three machine stages use the original sequential state encoding. The same final
program emits either the generator output or the adversary's challenge by varying
the list of output tapes.
-/

namespace Foundations.PRGSeqP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GGMHM GlueP ElGamalM PRGSeq

/-- Register 6 holds the accumulated output, 7 the unary counter and 8 the seed. -/
def pack (pw : List Bool) (B : ℕ) : Prog 42 :=
  putW 3 pw ⨾ .prim (.copy 4 8) ⨾ frmL 5 B [3,4] ⨾ frmL 10 B [6,7,8] ⨾ frmL 41 B [5,10]

def flatState (pw a k s : List Bool) :=
  encodeTuple [encodeTuple [pw,s], encodeTuple [a,k,s]]

theorem lf_pack (pw : List Bool) (B : ℕ) : (pack pw B).LoopFree :=
  ⟨loopFree_putW _ _, trivial, lf_frmL _ _ _, lf_frmL _ _ _, lf_frmL _ _ _⟩

theorem cf_pack (pw : List Bool) (B : ℕ) : (pack pw B).CoinFree := by
  have a := coinFree_putW (3 : Fin 42) pw
  have b := cf_frmL 5 B [3,4]
  have c := cf_frmL 10 B [6,7,8]
  have d := cf_frmL 41 B [5,10]
  simp only [Prog.CoinFree] at *
  simp [pack, Prog.coinFreeB, *]

theorem run_pack (pw : List Bool) (B : ℕ) (s : Store 42)
    (h5 : s 5 = []) (h10 : s 10 = []) (h41 : s 41 = [])
    (hB : 2*(pw.length+(s 6).length+(s 7).length+(s 8).length)+3 ≤ B) :
    run (pack pw B) s 41 = flatState pw (s 6) (s 7) (s 8) := by
  simp only [pack, run_seq, run_putW, run_prim, Prim.apply]
  rw [run_frmL_full 5 B [3,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [Function.update_apply] <;> omega)]
  rw [run_frmL_full 10 B [6,7,8] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;>
      simp [Function.update_apply, clrL] <;> omega)]
  rw [run_frmL 41 B [5,10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;>
      simp [Function.update_apply, clrL, h5, h10, GGM.length_encodeTuple'] <;> omega)]
  simp [Function.update_apply, clrL, h5, h10, h41, flatState]

/-- Generous common bound on all intermediate frames, including the partial accumulator. -/
def cap (p : PRG.Params) (m n sb : ℕ) :=
  16 * ((PRG.paramsWord p).length + (PRG.paramsWord (seqParams p m n sb)).length +
    p.seedLen + p.outLen + n*m + n + m + 1)

def prepQ (p : PRG.Params) (n B : ℕ) : Prog 42 :=
  putW 7 (List.replicate n true) ⨾ .prim (.copy 8 2) ⨾ pack (PRG.paramsWord p) B

theorem lf_prepQ (p : PRG.Params) (n B : ℕ) : (prepQ p n B).LoopFree :=
  ⟨loopFree_putW _ _, trivial, lf_pack _ _⟩

theorem cf_prepQ (p : PRG.Params) (n B : ℕ) : (prepQ p n B).CoinFree := by
  have a := coinFree_putW (7 : Fin 42) (List.replicate n true)
  have b := cf_pack (PRG.paramsWord p) B
  simp only [Prog.CoinFree] at *; simp [prepQ, Prog.coinFreeB, *]

def parsed (Q : Prog 42) (B : ℕ) := parseP [1,2] Q B

theorem cf_parsed {Q : Prog 42} (hc : Q.CoinFree) (B : ℕ) : (parsed Q B).CoinFree := by
  have h := cf_rdL (0 : Fin 42) 39 B [1,2]
  simp only [Prog.CoinFree] at *; simp [parsed, parseP, Prog.coinFreeB, *]

noncomputable def mach (Q : Prog 42) (B : ℕ) := parseM [1,2] Q B B

theorem deterministic_mach {Q : Prog 42} (hc : Q.CoinFree) (B : ℕ) : (mach Q B).Deterministic :=
  Kit.deterministic_machineC (.prog (parsed Q B)) (cf_parsed hc B) _ _ _

theorem run_mach {Q : Prog 42} (hl : Q.LoopFree) (hc : Q.CoinFree) (B : ℕ) (x y : List Bool)
    (hb : 2*x.length + 2*y.length+2 ≤ B) :
    (mach Q B).run (encodeTuple [x,y]) = PMF.pure (run Q (ld [1,2] [x,y]) 41) := by
  apply run_parseM _ (by unfold Reserved; decide) _ hl hc _ _ _ rfl
  · intro z hz; simp at hz; rcases hz with rfl | rfl <;> omega
  · rwa [StreamCipher.length_encodeTuple_two]

noncomputable def prepMP (p : PRG.Params) (m n sb : ℕ) :=
  mach (prepQ p n (cap p m n sb)) (cap p m n sb)

theorem run_prepMP (p : PRG.Params) (m n sb : ℕ) (s : List Bool) (hs : s.length = p.seedLen) :
    (prepMP p m n sb).run (PRG.challengeWord (seqParams p m n sb) s) = PMF.pure (sqW p [] s n) := by
  rw [prepMP, PRG.challengeWord, run_mach (lf_prepQ ..) (cf_prepQ ..) _ _ _ (by unfold cap; omega)]
  simp only [prepQ, run_seq, run_putW, run_prim, Prim.apply]
  rw [run_pack _ _ _ (by simp [ld,updApp,Function.update_apply])
    (by simp [ld,updApp,Function.update_apply]) (by simp [ld,updApp,Function.update_apply])
    (by simp [ld,updApp,Function.update_apply]; unfold cap; omega)]
  simp [ld,updApp,Function.update_apply,flatState,sqW]

/-- Parse the three components of the carried frame. -/
def unpack (B : ℕ) : Prog 42 := rdL 2 39 B [6,7,8]

theorem run_unpack (B : ℕ) (w a k s : List Bool)
    (ha : a.length < B) (hk : k.length < B) (hs : s.length < B) :
    run (unpack B) (ld [1,2] [w,encodeTuple [a,k,s]]) =
      Function.update (updApp (ld [1,2] [w,encodeTuple [a,k,s]]) [6,7,8] [a,k,s]) 2 [] := by
  apply run_rdL (by decide) _ _ _ _ _ rfl (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · simp [ld,updApp,Function.update_apply]
  · simp [ld,updApp,Function.update_apply]

def updateQ (m B : ℕ) : Prog 42 :=
  .ifBlank 7 (Prog.nop 6) (rdN 9 1 39 B ⨾ mvL 6 9 m ⨾ .prim (.copy 8 9) ⨾ .prim (.tail 7))

def stepQ (p : PRG.Params) (m B : ℕ) : Prog 42 :=
  unpack B ⨾ updateQ m B ⨾ pack (PRG.paramsWord p) B

theorem lf_stepQ (p : PRG.Params) (m B : ℕ) : (stepQ p m B).LoopFree :=
  ⟨lf_rdL _ _ _ _, ⟨trivial, lf_rdN _ _ _ _, lf_mvL _ _ _, trivial, trivial⟩, lf_pack _ _⟩

theorem cf_stepQ (p : PRG.Params) (m B : ℕ) : (stepQ p m B).CoinFree := by
  have a := cf_rdL (2 : Fin 42) 39 B [6,7,8]
  have b := cf_rdN (9 : Fin 42) 1 39 B
  have c := cf_mvL (6 : Fin 42) 9 m
  have d := cf_pack (PRG.paramsWord p) B
  simp only [Prog.CoinFree] at *; simp [stepQ,unpack,updateQ,Prog.nop,Prog.coinFreeB, *]

noncomputable def stepMP (p : PRG.Params) (m n sb : ℕ) :=
  mach (stepQ p m (cap p m n sb)) (cap p m n sb)

theorem run_stepMP (p : PRG.Params) (m n sb : ℕ) (a s y : List Bool) (k : ℕ)
    (ha : a.length ≤ n*m) (hs : s.length = p.seedLen) (hy : y.length = p.outLen)
    (hk : k ≤ n) :
    (stepMP p m n sb).run (encodeTuple [MultiTapeTM.frame y, encodeTuple [a,List.replicate k true,s]]) =
      PMF.pure (if k = 0 then sqW p a s 0
        else sqW p (a ++ y.take m) (y.drop m) (k-1)) := by
  let B := cap p m n sb
  have hb : 16 * ((PRG.paramsWord p).length + (PRG.paramsWord (seqParams p m n sb)).length +
      p.seedLen + p.outLen + n*m + n + m + 1) = B := rfl
  change (mach (stepQ p m B) B).run _ = _
  rw [run_mach (lf_stepQ ..) (cf_stepQ ..) _ _ _ (by
    simp [GGM.length_encodeTuple', Prog.length_frame]; omega)]
  simp only [stepQ,run_seq]
  rw [run_unpack _ _ _ _ _ (by omega) (by simp; omega) (by omega)]
  cases k with
  | zero =>
    rw [updateQ,run_ifBlank,if_pos (by simp [updApp,Function.update_apply,ld]),run_nop]
    rw [run_pack _ _ _ (by simp [updApp,Function.update_apply,ld])
      (by simp [updApp,Function.update_apply,ld]) (by simp [updApp,Function.update_apply,ld])
      (by simp [updApp,Function.update_apply,ld]; omega)]
    simp [flatState,sqW,updApp,Function.update_apply,ld]
  | succ k =>
    rw [updateQ,run_ifBlank,if_neg (by simp [updApp,Function.update_apply,ld]),
      run_seq,run_rdN (by decide) (by decide) (by decide) y [] _ _
        (by simp [updApp,Function.update_apply,ld]) (by simp [updApp,Function.update_apply,ld]) (by omega),
      run_seq,run_mvL (by decide),run_seq,run_prim,run_prim]
    simp only [Prim.apply]
    rw [run_pack _ _ _ (by simp [updApp,Function.update_apply,ld])
      (by simp [updApp,Function.update_apply,ld]) (by simp [updApp,Function.update_apply,ld])
      (by simp [updApp,Function.update_apply,ld]; omega)]
    simp [flatState,sqW,updApp,Function.update_apply,ld,List.replicate_succ]

/-- Output the concatenation of the accumulator and seed, optionally preceded by parameters. -/
def finalQ (w : Option (List Bool)) (B : ℕ) : Prog 42 :=
  unpack B ⨾ mvL 6 8 B ⨾ (match w with
    | none => frmL 41 B [6]
    | some pw => putW 3 pw ⨾ frmL 41 B [3,6])

theorem lf_finalQ (w : Option (List Bool)) (B : ℕ) : (finalQ w B).LoopFree := by
  cases w with
  | none => exact ⟨lf_rdL _ _ _ _,lf_mvL _ _ _,lf_frmL _ _ _⟩
  | some _ => exact ⟨lf_rdL _ _ _ _,lf_mvL _ _ _,loopFree_putW _ _,lf_frmL _ _ _⟩

theorem cf_finalQ (w : Option (List Bool)) (B : ℕ) : (finalQ w B).CoinFree := by
  have a := cf_rdL (2 : Fin 42) 39 B [6,7,8]
  have b := cf_mvL (6 : Fin 42) 8 B
  have c := cf_frmL 41 B [6]
  have d := cf_frmL 41 B [3,6]
  have e := fun w => coinFree_putW (3 : Fin 42) w
  simp only [Prog.CoinFree] at *
  cases w <;> simp [finalQ,unpack,Prog.coinFreeB, *]

noncomputable def finalMP (p : PRG.Params) (m n sb : ℕ) (adv : Bool) :=
  mach (finalQ (if adv then some (PRG.paramsWord (seqParams p m n sb)) else none)
    (cap p m n sb)) (cap p m n sb)

theorem run_finalMP (p : PRG.Params) (m n sb : ℕ) (adv : Bool) (a s : List Bool)
    (ha : a.length ≤ n*m) (hs : s.length = p.seedLen) :
    (finalMP p m n sb adv).run (sqW p a s 0) = PMF.pure (if adv then
      PRG.challengeWord (seqParams p m n sb) (a++s) else encodeTuple [a++s]) := by
  let B := cap p m n sb
  have hb : 16 * ((PRG.paramsWord p).length + (PRG.paramsWord (seqParams p m n sb)).length +
      p.seedLen + p.outLen + n*m + n + m + 1) = B := rfl
  unfold finalMP sqW
  rw [run_mach (lf_finalQ ..) (cf_finalQ ..) _ _ _ (by
    simp [GGM.length_encodeTuple']; unfold cap; omega)]
  change PMF.pure (run (finalQ _ B) _ 41) = _
  simp only [finalQ,run_seq]
  rw [run_unpack _ _ _ _ _ (by omega) (by simp; omega) (by omega), run_mvL (by decide)]
  have htake : s.take B = s := List.take_of_length_le (by omega)
  cases adv
  · simp only [Bool.false_eq_true, if_false]
    rw [run_frmL 41 B [6] _ (by decide) (by decide) (by
      intro i hi; simp at hi; subst i; simp [ld,updApp,Function.update_apply,htake]; omega)]
    simp [ld,updApp,Function.update_apply,htake]
  · simp only [if_true,run_seq,run_putW]
    rw [run_frmL 41 B [3,6] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl | rfl <;>
        simp [ld,updApp,Function.update_apply,htake] <;> omega)]
    simp [PRG.challengeWord,ld,updApp,Function.update_apply,htake]

end Foundations.PRGSeqP

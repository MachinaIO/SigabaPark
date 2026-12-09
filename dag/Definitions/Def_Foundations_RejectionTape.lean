import Definitions.Def_Foundations_RejectionRouter
import Definitions.Def_Foundations_PKE_HybridLookup
import Definitions.Def_Foundations_MachineRoutine_Seq

/-! Boneh–Shoup Theorem 9.1, p. 363. The decryption branch of the CPA
simulation uses six tapes. The private state encodes the list of ciphertexts
as a tuple, so a previously issued empty ciphertext can be recognized. -/
namespace Foundations.RejectionTape

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open PKE.HybridRelay (lookup lookup_result lookup_inputs lookup_lf lookup_coinFree scan_count)

/-- Copy the query and log into the scanner registers, then restore them and
encode the answer: empty for a replay, a single false bit for fresh rejection. -/
def start : Prog 6 := .seq (.prim (.copy 1 0)) (.prim (.copy 0 2))

def finish : Prog 6 :=
  .prim (.copy 2 0) ⨾ .prim (.copy 0 1) ⨾ .prim (.clear 1) ⨾
    .ifBlank 4 (.prim (.cons 1 false)) (Prog.nop 1) ⨾
    .prim (.clear 3) ⨾ .prim (.clear 4) ⨾ .prim (.clear 5)

def program (W n : ℕ) : Prog 6 := start ⨾ lookup W n ⨾ finish

theorem loopFree (W n : ℕ) : (program W n).LoopFree := by
  simp [program, start, finish, LoopFree, Prog.nop, lookup_lf]

theorem coinFree (W n : ℕ) : (program W n).CoinFree := by
  have hh := lookup_coinFree W n
  simpa [program,start,finish,Prog.CoinFree,Prog.coinFreeB,Prog.nop] using hh

theorem count (W n : ℕ) : (program W n).pcount = n * (8*W+8) + 15 := by
  simp [program,start,finish,Prog.nop,PKE.HybridRelay.lookup,pcount,scan_count]
  omega

theorem law (W n : ℕ) (cs : List (List Bool)) (w : List Bool) (hn : cs.length ≤ n)
    (hw : ∀ c ∈ cs, c.length < W) :
    (program W n).run (Inline.layout (m := 3) w [] (encodeTuple cs)) =
      Inline.layout w (RejectionRouter.rejectWord cs w) (encodeTuple cs) := by
  let v := start.run (Inline.layout (m := 3) w [] (encodeTuple cs))
  let z := (lookup W n).run v
  have v0 : v 0 = encodeTuple cs := by simp [v,start,run_seq,run_prim,Prim.apply,Inline.layout]
  have v1 : v 1 = w := by simp [v,start,run_seq,run_prim,Prim.apply,Inline.layout]
  have v5 : v 5 = [] := by simp [v,start,run_seq,run_prim,Prim.apply,Inline.layout]
  have z0 : z 0 = encodeTuple cs := (lookup_inputs W n v 0 (by simp)).trans v0
  have z1 : z 1 = w := (lookup_inputs W n v 1 (by simp)).trans v1
  have z4 := lookup_result W n cs v hn hw v0 v5
  change z 4 = _ at z4
  rw [v1] at z4
  change finish.run z = _
  funext i
  by_cases h : w ∈ cs <;> fin_cases i <;>
    simp [finish,run_seq,run_prim,run_ifBlank,Prim.apply,Prog.nop,z4,z0,z1,
      RejectionRouter.rejectWord,h,Inline.layout]

/-- Polynomial scan time on stores with at most B bits per tape. -/
def clock (W n B : ℕ) : ℕ :=
  let c := n * (8*W+8) + 15
  c * (2*(B+c)+5)

noncomputable def routine (W n B : ℕ) : Relay.FwdRoutine 6 1 :=
  fwdF (liftOps (ops' := 1) (XProg.prog (program W n)).compile) (clock W n B)

theorem realizes {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (W n B : ℕ) (cs : List (List Bool)) (w : List Bool) (hn : cs.length ≤ n)
    (hw : ∀ c ∈ cs, c.length < W) (hq : w.length ≤ B) (hl : (encodeTuple cs).length ≤ B) :
    Relay.FwdRuns O (routine W n B) (Inline.layout (m := 3) w [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout w (RejectionRouter.rejectWord cs w) (encodeTuple cs),u)) := by
  let p := program W n
  let s := Inline.layout (m := 3) w [] (encodeTuple cs)
  have fits : Fits s (fun _ => B) := by
    intro i
    simp only [s,Inline.layout]
    fin_cases i <;> simp_all
  have ht := timeBoundT_le_pcount p (loopFree W n) (fun _ => B) (fun _ => le_refl B)
  rw [show p.pcount = _ from count W n] at ht
  have h := SRuns.lift (ops' := 1) (srunsProg (.prog p) (ElGamalM.wf_of_lf _ (loopFree ..)) (fun _ => B))
  have hh := h.mono (show XProg.timeBoundT (.prog p) (fun _ => B) ≤ clock W n B from ht)
    (P' := fun x => x = s) (fun _ e => e ▸ fits)
  have h' := fwdRuns_of_sruns O _ _ hh s rfl
  simpa [routine,s,p,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (coinFree W n),
    law W n cs w hn hw,ProbOracleComp.runWith_sample] using h'

end Foundations.RejectionTape

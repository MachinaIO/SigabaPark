import Definitions.Def_Foundations_ModuloChallenge
import Definitions.Def_Foundations_QFetchU

/-! Fixed-choice implementation of the prefix test in Boneh–Shoup Theorem 3.6.
The machine appends a candidate and suffix, frames the result as the actual
PRG challenge, and passes it to the supplied randomized distinguisher. -/
namespace Foundations.NextBitSuffix
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing

def headWord (p : PRG.Params) := MultiTapeTM.frame (PRG.paramsWord p)
def format (p : PRG.Params) (y : List Bool) : Prog 34 :=
  putW 1 (headWord p) ⨾ NumberKit.emitW 0 y ⨾ DHM.outP 0 p.outLen

noncomputable def prep (p : PRG.Params) (y : List Bool) := (format p y).toMachine 0 1 p.outLen
noncomputable def machine (p : PRG.Params) (i : Fin p.outLen) (y : List Bool) (A : Machine) :=
  QFetchU.machine (unary i.val) i.val ((prep p y).andThenLin A)

theorem prep_law (p : PRG.Params) (x y : List Bool) (h : x.length+y.length=p.outLen) :
    (prep p y).run x = PMF.pure (PRG.challengeWord p (x++y)) := by
  have hw : (format p y).WF := ⟨wf_putW ..,NumberKit.wf_emitW ..,DHM.wf_outP ..⟩
  have hc : (format p y).CoinFree := by
    have h₁ := coinFree_putW (1 : Fin 34) (headWord p)
    have h₂ := NumberKit.coinFree_emitW (0 : Fin 34) y
    have h₃ := DHM.cf_outP 0 p.outLen
    simp only [format,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨h₁,h₂,h₃⟩
  rw [prep,run_toMachine _ hw _ _ _ _ (by omega),law_eq_run_of_coinFree _ hc,PMF.pure_map]
  simp only [format,run_seq,run_putW,NumberKit.run_emitW]
  rw [DHM.run_outP (by decide)]
  · simp [inputStore,headWord,PRG.challengeWord,encodeTuple_cons,encodeTuple_nil,
      List.take_of_length_le (show (x++y).length ≤ p.outLen by simp [← h])]
  · simp [inputStore,h]

def count (p : PRG.Params) := (headWord p).length+4*p.outLen+5
def budget (p : PRG.Params) :=
  let n := p.outLen
  let c := count p
  let s := 60*c+4
  2*n+2+c*(2*(n+c)+5)+(2*(n+c)+2)+6*s*3^34*Machine.entryBits 34 s 0

theorem prep_cost (p : PRG.Params) (y : List Bool) (hy : y.length ≤ p.outLen) :
    (prep p y).cost ≤ budget p := by
  have hl : (format p y).LoopFree := ⟨loopFree_putW ..,DHM.lf_emitW ..,DHM.lf_outP ..⟩
  have c : (format p y).pcount ≤ count p := by
    simp only [format,pcount,pcount_putW,DHM.pcount_emitW,DHM.pcount_outP,count]; omega
  have s : (format p y).size+4 ≤ 60*count p+4 := by
    have := DHM.size_le_of_loopFree hl; omega
  have he : Machine.entryBits 34 ((format p y).size+4) 0 ≤ Machine.entryBits 34 (60*count p+4) 0 := by
    have := Nat.size_le_size s; simp only [Machine.entryBits] at *; omega
  have t := timeBound_le_pcount _ hl p.outLen
  have l := lenBound_le_pcount _ hl p.outLen
  simp only [prep,cost_toMachine,totalTime,pow_zero,Nat.mul_one,budget]
  gcongr <;> first | exact he | exact s | exact l.trans (by omega) | exact t.trans (by gcongr)

end Foundations.NextBitSuffix

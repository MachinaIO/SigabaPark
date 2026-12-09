import Definitions.Def_Foundations_OkamotoSessionOpenPrice
import Definitions.Def_Foundations_OkamotoSessionCompare

namespace Foundations.OkamotoSessionRawFork
open SigabaNeo Cslib Cslib.Probability DLog SigmaActiveFiveGame IDHostCircuit
open SigmaNativeProbeCapture SigmaNativeFinalResume
open scoped ENNReal
abbrev Wd := List Bool
def read (w : Wd) := (nth 0 w,nth 1 w)
noncomputable def raw (P : ZpParams) (p : SigmaProtocol.Params) (t N T cap : ℕ) (ctx : Wd)
    (q : Fin 2 × Wd) (s : Wd) :=
  if q.1=0 then ((OkamotoSessionOpen.machine P t cap (OkamotoSessionRetire.args N T)).run (encodeTuple [s,ctx])).map read
  else ((OkamotoSessionRetire.handler P p N T cap).M.run (encodeTuple [s,q.2])).map read
def Admissible (N T : ℕ) (s ctx : Wd) (bank : Bank) :=
  s=false::pack bank ∧ bank.length≤T ∧ (encodeTuple [s,ctx]).length≤N
noncomputable def replace (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q)
    (T : ℕ) (pre : Wd) (bank : Bank) (r : ZMod P.q × ZMod P.q) :=
  let m := Okamoto.model P v h
  read (SigmaOrRawOpen.reply T false bank (m.vword (m.linear 0 r)) (pre++Turing.MultiTapeTM.frame (m.xword r)))
open Classical in
noncomputable def ideal (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params)
    (t N T cap : ℕ) (pre : Wd) (q : Fin 2 × Wd) (s : Wd) :=
  let ctx := encodeTuple [P.elt h.val,pre]
  if e : q.1=0 ∧ ∃ bank,Admissible N T s ctx bank then
    (OkamotoAdaptiveNonce.idealPair P.q).map (replace P v h T pre e.2.choose)
  else raw P p t N T cap ctx q s
theorem step (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params)
    (t N T cap : ℕ) (pre : Wd) (fit : (encodeTuple [P.elt h.val,pre]).length≤cap) (q : Fin 2 × Wd) (s : Wd) :
    CloseTo (raw P p t N T cap (encodeTuple [P.elt h.val,pre]) q s) (ideal P v h p t N T cap pre q s)
      (OkamotoAdaptiveNonce.error P.q t+OkamotoAdaptiveNonce.error P.q t) := by
  classical
  simp only [ideal]
  split
  next e =>
    obtain ⟨eq,space,len⟩ := e.2.choose_spec
    rw [raw,if_pos e.1]
    have len' : (encodeTuple [false::pack e.2.choose,encodeTuple [P.elt h.val,pre]]).length ≤ N := eq ▸ len
    have law := OkamotoSessionOpen.opening P v h t cap (OkamotoSessionRetire.args N T) false e.2.choose pre space fit len'
    have routed := (congrArg (fun z => (OkamotoSessionOpen.machine P t cap (OkamotoSessionRetire.args N T)).run
      (encodeTuple [z,encodeTuple [P.elt h.val,pre]])) eq).trans law
    rw [routed,PMF.map_comp]
    exact (OkamotoAdaptiveNonce.pair_close P.q t).map _
  next => intro E;exact le_self_add
noncomputable def probe (A : Machine 5) (x : Wd) (O : Fin 2 × Wd → StateT Wd PMF Wd) :=
  (uniformWord A.time).bind fun b =>
    (ProbOracleComp.runWith O (scan A x b (A.machine.initialConfig x)) (false::pack [])).map Prod.fst
theorem capture (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (p : SigmaProtocol.Params)
    (A : Machine 5) (t N T cap : ℕ) (pre x : Wd) (fit : (encodeTuple [P.elt h.val,pre]).length≤cap) :
    CloseTo (probe A x (raw P p t N T cap (encodeTuple [P.elt h.val,pre])))
      (probe A x (ideal P v h p t N T cap pre))
      (A.time*(OkamotoAdaptiveNonce.error P.q t+OkamotoAdaptiveNonce.error P.q t)) := by
  apply CloseTo.bind_right
  intro b hb
  apply CloseTo.map
  rw [←BitString.length_of_mem_support_uniformList hb]
  apply (bound A x b _).closeTo_runWith
  intro q s
  cases q with
  | inl n => intro E;simp
  | inr q => simpa using step P v h p t N T cap pre fit q s
end Foundations.OkamotoSessionRawFork

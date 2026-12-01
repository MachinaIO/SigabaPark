import Definitions.Def_Foundations_OAEPHonestChecks
import CslibFrontier.Probability.PMF.Uniform

/-! Recombination of the independent checksum and mask tables into one
eager random oracle. Both the challenge and all adaptive public queries
see the same reply at a repeated address. -/
namespace Foundations.OAEPChecksumTables
open SigabaNeo Cslib Cslib.Probability ROM OAEPPlusROM OAEPCheckCommands OAEPChecksumClient OAEPHonestChecks
open scoped ENNReal

abbrev Table (w : Widths) := X w → R w
def tagged : Word → Bool
  | false::true::_ => true
  | _ => false

def mix (w : Widths) (a t : Table w) (x : X w) :=
  if tagged (OAEPBoundedEager.code _ x) then t x else a x

def swap (w : Widths) : Table w × Table w ≃ Table w × Table w where
  toFun p := (mix w p.1 p.2,mix w p.2 p.1)
  invFun p := (mix w p.1 p.2,mix w p.2 p.1)
  left_inv p := by ext x i <;> simp only [mix] <;> split <;> simp_all
  right_inv p := by ext x i <;> simp only [mix] <;> split <;> simp_all

noncomputable def tables (w : Widths) := Probability.PMF.pi fun _ : X w => coins w

theorem joint {α : Type} (w : Widths) (observe : Table w → PMF α) :
    ((tables w).bind fun a => (tables w).bind fun t => observe (mix w a t))=(tables w).bind observe := by
  classical
  unfold tables coins
  rw [Probability.PMF.pi_uniformOfFintype]
  exact Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (swap w) observe

theorem raw_mix (w : Widths) (a t : Table w) (q : Word) :
    rawAt w (mix w a t) q = if tagged q then rawAt w t q else rawAt w a q := by
  by_cases fit : q.length≤(params w).maxInput <;>
    cases h : tagged q <;> simp [rawAt,fit,mix,OAEPBoundedEager.code_key,h]

def g (sa : Bool) (w : Widths) (a : Table w) (r : Word) :=
  (rawAt w a (false::false::r)).take (if sa then w.msg+w.tag else w.msg)
def h (w : Widths) (a : Table w) (s : Word) := (rawAt w a (true::false::s)).take w.seed

noncomputable def single (sa : Bool) (w : Widths) (F I : Word → Word) (bit : Bool)
    (q : Fin 3 × Word) (st : List Word × Table w) :=
  honest sa w (g sa w st.2) (h w st.2) F I (rawAt w st.2) bit q st

def inject (w : Widths) (a : Table w) (st : List Word × Table w) := (st.1,mix w a st.2)

theorem port (sa : Bool) (w : Widths) (a : Table w) (F I : Word → Word) (bit : Bool)
    (q : Fin 3 × Word) (st : List Word × Table w) :
    ((honest sa w (g sa w a) (h w a) F I (rawAt w a) bit q st).map
      (fun z => (z.1,inject w a z.2)))=single sa w F I bit q (inject w a st) := by
  obtain ⟨seen,t⟩ := st
  have hg : g sa w (mix w a t)=g sa w a := by funext r;simp [g,raw_mix,tagged]
  have hh : h w (mix w a t)=h w a := by funext s;simp [h,raw_mix,tagged]
  have ht : sumAt w (mix w a t)=sumAt w t := by funext k;simp [sumAt,raw_mix,tagged]
  have pub (x : Word) : fullRaw w (rawAt w a) t x=fullRaw w (rawAt w (mix w a t)) (mix w a t) x := by
    match x with
    | false::true::_ | true::_ | [] | [false] | false::false::_ => simp [fullRaw,raw_mix,tagged]
  simp only [single,inject,hg,hh,honest,honestDec,ht,←pub]
  split
  · rw [PMF.pure_map]
  split
  · generalize decodeArgs 2 q.2=args
    match args with
    | some [m,n] => by_cases ok : m.length=w.msg ∧ n.length=w.msg <;> simp [ok,PMF.pure_map,PMF.map_comp,Function.comp_def]
    | none | some [] | some [_] | some (_::_::_::_) => simp [PMF.pure_map]
  · rw [PMF.pure_map]

theorem coupled (sa : Bool) (w : Widths) (F I : Word → Word) (bit : Bool)
    (A : Machine 3) (arg : Word) :
    let st : List Word × OAEPChecksumDecryptionLaw.K w := ([],fun _ => none)
    CloseTo ((tables w).bind fun a => (A.runWith (handler
      (choose sa w (g sa w a) (h w a) F I (rawAt w a) bit)
      (FOFalsePositive.lazy (coins w) (commit w) (fun c : Claim w => c.map Prod.fst) none)) arg st).map Prod.fst)
      ((tables w).bind fun t => (A.runWith (single sa w F I bit) arg ([],t)).map Prod.fst)
      (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  dsimp only
  rw [←joint w (fun t => (A.runWith (single sa w F I bit) arg ([],t)).map Prod.fst)]
  apply CloseTo.bind_right;intro a _
  have fixed := honest_to_exposed sa w (g sa w a) (h w a) F I (rawAt w a) bit A arg
  dsimp only at fixed
  convert fixed using 1
  simp only [complete,RandomOracle.complete_empty,PMF.bind_map,Function.comp_apply]
  apply Probability.PMF.bind_congr_on_support
  intro t _
  have eq := ProbOracleComp.runWith_map_state _ _ (inject w a) (port sa w a F I bit)
    (A.machine.runOracle A.time arg) ([],t)
  exact (congrArg (PMF.map Prod.fst) eq).symm.trans (by rw [PMF.map_comp];rfl)

end Foundations.OAEPChecksumTables

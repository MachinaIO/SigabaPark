import Definitions.Def_Foundations_RSAFDHPairedInverter
import Definitions.Def_Foundations_PRF

/-! # Switching the signing bit in randomized RSA-FDH
For fixed-width messages the PRF challenger for one-bit outputs implements
the same persistent bit table used to select the RSA signature root. The
adaptive driver translates each signing request into a single PRF query. -/
namespace Foundations.RSAFDHSigningBits
open SigabaNeo Cslib RSARevealResidues RSAFDHBranch RevealInversion RSAFDHPairedInverter
abbrev Message (w : ℕ) := Fin w → Bool
abbrev Word := List Bool

def bits (w : ℕ) : PRF.Funs w 1 ≃ (Message w → Bool) where
  toFun F i := F i 0
  invFun b i _ := b i
  left_inv F := by funext i j; exact congrArg (F i) (Subsingleton.elim _ _)
  right_inv _ := rfl

noncomputable def bitHost (w : ℕ) (b : Message w → Bool) (q : Fin 1 × Word) (s : Unit) :=
  if q.2.length=w then PMF.pure ([b (PRF.wordFun w q.2)],s) else PMF.pure ([],s)

theorem hostLaw (w : ℕ) (F : PRF.Funs w 1) :
    PRF.evalOracle w (PRF.applyFun F) = bitHost w (bits w F) := by
  funext q s
  by_cases len : q.2.length=w <;> simp [PRF.evalOracle,PRF.applyFun,bitHost,len,PRF.funWord,bits,List.ofFn_succ]

variable {w n : ℕ}
noncomputable def driver (e : ℕ) (A : Forger (Message w) n) (roots : Message w → Bool → Z n) :
    ℕ → Transcript (Message w) (Bool × Z n) →
      ProbOracleComp (fun _ : Fin 1 × Word => Word)
        (Option (((Message w) × (Bool × Z n)) × Transcript (Message w) (Bool × Z n)))
  | 0,_ => pure none
  | t+1,l => match A (fun i b => (roots i b)^e) l with
    | .inr ans => pure (some (ans,l))
    | .inl i => do
      let y ← ProbOracleComp.query (0,PRF.funWord i)
      let b := y.headD false
      driver e A roots t ((i,b,roots i b)::l)

theorem runBits (e : ℕ) (A : Forger (Message w) n) (roots : Message w → Bool → Z n) (b : Message w → Bool)
    (t : ℕ) (l : Transcript (Message w) (Bool × Z n)) :
    ProbOracleComp.runWith (bitHost w b) (driver e A roots t l) () =
      PMF.pure (run A (fun i c => (roots i c)^e) (fun i => some (signed roots b i)) t l,()) := by
  induction t generalizing l with
  | zero => simp [driver,run]
  | succ t ih =>
    cases ch : A (fun i c => (roots i c)^e) l with
    | inr ans => simp [driver,run,ch]
    | inl i =>
      have len : (PRF.funWord i).length=w := by simp [PRF.funWord]
      simp [driver,run,ch,bitHost,len,PRF.wordFun_funWord,signed,ih]

noncomputable def bitGame (p : PRF.Params) (A : Machine 1) :=
  (Probability.PMF.uniformOfFintype (Message p.inLen → Bool)).bind fun b =>
    A.runWith (bitHost p.inLen b) (PRF.paramsWord p) ()

theorem experiment (p : PRF.Params) (width : p.outLen=1) (A : Machine 1) :
    PRF.prfExp p (PRF.idealFun p) A = bitGame p A := by
  rcases p with ⟨s,k,w,m⟩
  subst_vars
  unfold PRF.prfExp PRF.idealFun bitGame
  simp only [PMF.bind_map]
  rw [← Probability.PMF.uniformOfFintype_map_equiv (bits w),PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext F
  simp [Function.comp_def,hostLaw]
end Foundations.RSAFDHSigningBits

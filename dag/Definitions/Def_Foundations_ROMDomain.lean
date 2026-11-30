import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_PRF
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # Domain separation for two ideal modes
A two-port client supplies an n-bit input to either mode. The host prefixes one bit specifying
the port, and submits the resulting word to one random oracle. For every clocked machine this
has exactly the output law of a table sampled independently at every (mode,input) pair.
This is the ideal domain-separation step in §8.10.3; HMAC and sponge indifferentiability
require additional assumptions and games. -/
namespace Foundations.ROMDomain
open SigabaNeo Cslib ROM

abbrev Key (n : ℕ) := Bool × (Fin n → Bool)
def code (n : ℕ) : Key n ↪ Word where
  toFun k := k.1 :: List.ofFn k.2
  inj' := by rintro ⟨a,x⟩ ⟨b,y⟩ h; simpa using h

def translate (n : ℕ) (q : Fin 2 × Word) : ProbOracleComp (fun _ : Key n => Word) Word :=
  if q.2.length = n then ProbOracleComp.query (decide (q.1 = 1),PRF.wordFun n q.2)
  else pure []

noncomputable def real (n m : ℕ) (A : Machine 2) (input : Word) :=
  (A.runWith (fun q => if q.2.length = n then ROM.hash ⟨n+1,m⟩ false (decide (q.1 = 1)::q.2)
    else pure []) input empty).map Prod.fst

noncomputable def ideal (n m : ℕ) (A : Machine 2) (input : Word) :=
  (Probability.PMF.pi (fun _ : Key n => Probability.PMF.uniformOfFintype (Fin m → Bool))).bind
    fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
      (fun k => PMF.pure (List.ofFn (f k))))
      (ProbOracleComp.simulate (translate n) (A.machine.runOracle A.time input))

theorem exact_modes (n m : ℕ) (A : Machine 2) (input : Word) :
    real n m A input = ideal n m A input := by
  have h := lazy_eq_eager (α := Word) ⟨n+1,m⟩ (code n) (by intro i; change (i.1 :: List.ofFn i.2).length ≤ n+1; simp)
    false (ProbOracleComp.simulate (translate n) (A.machine.runOracle A.time input))
  rw [ProbOracleComp.runWith_simulate] at h
  refine Eq.trans ?_ h
  unfold real Machine.runWith
  congr 2
  funext q s
  by_cases hv : q.2.length = n
  · simp only [translate,hv,ite_true,ProbOracleComp.runWith_query]
    have hw := PRF.funWord_wordFun q.2
    rw [hv] at hw
    change ROM.hash _ false (_ :: q.2) s = ROM.hash _ false (_ :: PRF.funWord (PRF.wordFun n q.2)) s
    rw [hw]
  · simp [translate,hv,ProbOracleComp.runWith_pure]; rfl
end Foundations.ROMDomain

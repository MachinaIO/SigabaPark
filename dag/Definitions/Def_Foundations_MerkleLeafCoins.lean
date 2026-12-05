import Definitions.Def_Foundations_MerkleStatelessSecurity
import Definitions.Def_Foundations_PRFOutputBlocks
import Definitions.Def_Foundations_RevocationTreeSetup
import Definitions.Def_Foundations_SigmaCoinDenominator
import CslibFrontier.Foundations.Data.BitString.Binary

/-! # Fair-coin tape implementation of the stateless Merkle leaf draw

For a power-of-two branching factor the signer draws exactly one block of
fair bits per level. Replacing every ideal leaf draw by this tape sampler
preserves the full adaptive run under an arbitrary stateful signing oracle.
An unrestricted branching factor needs a dyadic denominator for exact draws. -/
namespace Foundations.MerkleLeafCoins
open SigabaNeo Cslib Cslib.Probability.PMF MerkleIndexedForger MerkleTreeOracle IndexedSignatureTree

def blocks (w d : ℕ) : (Fin (d*w) → Bool) ≃ (Fin d → Fin (2^w)) :=
  (PRFOutputBlocks.flattenEquiv d w).symm.trans (Equiv.arrowCongr (Equiv.refl _) (BitString.equivFin w))

def decode (w d : ℕ) (x : List Bool) := blocks w d (PRF.wordFun (d*w) x)
noncomputable def machine (w d : ℕ) := RevocationTree.Setup.bits (d*w)

theorem law (w d : ℕ) : ((machine w d).run []).map (decode w d)=uniformOfFintype (Fin d → Fin (2^w)) := by
  rw [machine,RevocationTree.Setup.bits_run]
  change ((uniformOfFintype (Fin (d*w) → Bool)).map PRF.funWord).map (decode w d)=_
  rw [PMF.map_comp]
  simpa [decode,Function.comp_def,PRF.wordFun_funWord] using uniformOfFintype_map_equiv (blocks w d)

theorem cost (w d : ℕ) : (machine w d).cost≤GGMHM.KM*(3*(d*w)+2)^2 := RevocationTree.Setup.bits_cost _

noncomputable def draw (w d : ℕ) : ProbComp (Fin d → Fin (2^w)) :=
  let M := machine w d
  decode w d <$> M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time []

theorem exactDraw (w d : ℕ) : (draw w d).eval=uniformOfFintype (Fin d → Fin (2^w)) := by
  rw [draw,ProbComp.eval_map];exact law w d

noncomputable def request {W K C : Type} (w d : ℕ) (m : W) :
    ProbOracleComp (SignReply (Fin (2^w)) W K C) (List (Fin (2^w)) × PathSig K C) := do
  let n ← ProbOracleComp.sample (draw w d)
  let p := List.ofFn n
  let sig ← ProbOracleComp.query (spec:=SignReply (Fin (2^w)) W K C) (m,p)
  pure (p,sig)

theorem simulation {W K C α σ : Type} (w d : ℕ)
    (U : ProbOracleComp (fun _ : W => List (Fin (2^w)) × PathSig K C) α)
    (O : (q : W × List (Fin (2^w))) → StateT σ PMF (PathSig K C)) (st : σ) :
    ProbOracleComp.runWith O (ProbOracleComp.simulate (request w d) U) st =
      ProbOracleComp.runWith O (ProbOracleComp.simulate (leaf (d:=d)) U) st := by
  simp only [ProbOracleComp.runWith_simulate]
  congr 1
  funext q s
  simp only [request,leaf,ProbOracleComp.runWith_sample_bind,exactDraw,ProbComp.eval_uniform]

theorem necessary (q d : ℕ) [NeZero q] (M : Machine) (x : List Bool)
    (read : List Bool → Fin d → Fin q) (eq : (M.run x).map read=uniformOfFintype (Fin d → Fin q)) :
    q^d ∣ 2^M.time := by simpa using SigmaCoinDenominator.divisor M x read eq

end Foundations.MerkleLeafCoins

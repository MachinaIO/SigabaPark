import Definitions.Def_Foundations_GaloisKeyedIntegrity
import Definitions.Def_Foundations_CBC_Impl

/-! Full-tag integrity for the book's fixed-96-bit-nonce GCM branch under a
block-cipher key. Count accepted encryption blocks and the two final queries
in the PRP/PRF switching charge. -/
namespace Foundations.GaloisBlockIntegrity
open SigabaNeo Cslib GaloisPRFObserver GaloisBlockQueries Probability.PMF
noncomputable def permutations : PMF (Bits → Bits) :=
  (uniformOfFintype (Equiv.Perm Bits)).map (fun σ => (σ : Bits → Bits))

theorem switching (a : Program Bool) (q : ℕ) (hq : a.IsQueryBounded q) :
    |observed permutations a - observed (uniformOfFintype (Bits → Bits)) a| ≤ (q.choose 2 : ℝ)/2^128 := by
  unfold observed prob
  simp only [show {x : Bool | x=true} = {true} from rfl,PMF.toOuterMeasure_apply_singleton,
    permutations,PMF.bind_map,Function.comp_def,run,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.pure_bind]
  rw [ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (uniformOfFintype (Equiv.Perm Bits))
        (fun σ => (σ : Bits → Bits)) a,
      ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (uniformOfFintype (Bits → Bits)) (fun (f : Bits → Bits) x => f x) a]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro ω
  have e := RandomPermutation.abs_sub_uniformPerm_uniformFunc_le
    (ProbOracleComp.isQueryBounded_fixCoins hq ω) PMF.pure true
  simp only [PMF.bind_pure,monad_bind_eq_bind] at e
  have hc : (Fintype.card Bits : ℝ) = 2^128 := by change (Fintype.card (BitString 128) : ℝ) = _; rw [BitString.card]; norm_num
  rw [hc,← div_eq_mul_inv] at e
  exact e

def params (s k : ℕ) : BlockCipher.Params := ⟨s,k,128⟩
noncomputable def round (s k : ℕ) (I : Impl BlockCipher.sig) (key : BitString k) (x : Bits) :=
  PRF.wordFun 128 (CBCI.eF (params s k) I (PRF.funWord key) (PRF.funWord x))
noncomputable def keyed (s k : ℕ) (I : Impl BlockCipher.sig) :=
  (uniformOfFintype (BitString k)).map (round s k I)

theorem primitive (s k : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    (key : BitString k) (x : Bits) :
    BlockCipher.enc (params s k) I (PRF.funWord key) (PRF.funWord x) =
      PMF.pure (PRF.funWord (round s k I key x)) := by
  rw [CBCI.enc_eq_eF]
  have hl := (CBCI.hM_enc (params s k) I hc (by decide : 0 < 128) _ (PRF.funWord_length key) _ (PRF.funWord_length x)).2
  change (CBCI.eF _ _ _ _).length = 128 at hl
  unfold round
  have e := PRF.funWord_wordFun (CBCI.eF (params s k) I (PRF.funWord key) (PRF.funWord x))
  rw [hl] at e
  exact congrArg PMF.pure e.symm

theorem integrity (s k : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    {L : ℕ} (B Q : ℕ) (ask : Ask L) (submit : Submit) :
    let a := observer B ask submit Q []
    let q := Q*(L+2)+2
    (∀ key x, BlockCipher.enc (params s k) I (PRF.funWord key) (PRF.funWord x) =
      PMF.pure (PRF.funWord (round s k I key x))) ∧ a.IsQueryBounded q ∧
    prob (realGame (keyed s k I) B Q ask submit) (·=true) ≤
      |observed (keyed s k I) a-observed permutations a| + (q.choose 2 : ℝ)/2^128 + ((B+1 : ℕ) : ℝ)/2^128 := by
  dsimp only
  let a := observer B ask submit Q []
  have hq := calls B Q ask submit []
  refine ⟨primitive s k I hc,hq,(reduction _ B Q ask submit).trans ?_⟩
  apply add_le_add_left
  exact (abs_sub_le _ (observed permutations a) _).trans (add_le_add_right (switching a _ hq) _)

end Foundations.GaloisBlockIntegrity

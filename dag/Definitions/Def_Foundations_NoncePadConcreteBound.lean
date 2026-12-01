import Definitions.Def_Foundations_NoncePadIdealTable

/-! Theorem 7.10 with the actual one-channel reduction in both native PRF games. -/
set_option maxHeartbeats 80000
namespace Foundations.NoncePadConcreteBound
open SigabaNeo Cslib NonceWordFilter NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal
theorem bit (μ : PMF (W × Unit)) :
    prob (μ.map (fun z => MAC.Accepts z.1)) (·=true)=outputsOne μ := by
  unfold outputsOne prob
  rw [PMF.toOuterMeasure_map_apply]
  simp [Set.preimage,MAC.Accepts]

attribute [local irreducible] NoncePadFiltered.machine NoncePadJournalDriver.machine NoncePadPairJournal.machine
private theorem average {p : NonceMAC.Params} {Y K : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (seed : PMF K) (pads : PMF (N p → Y)) (hash : K → M p → Y) (enc : Y → W) (read : W → Option Y)
    (inverse : ∀ y,read (enc y)=some y) (fallback : NonceFilteredTrace.Item p Y) (a : WordProgram) :
    ((seed.bind fun k => pads.bind fun g =>
      let t := fun q : Args p => sign hash k (g q.2) q.1
      (evaluate t (adapt enc a [])).map (NonceWordGame.score enc t)) true)≤
      maskedNonceStrongGame seed pads hash (forger enc read fallback a) true := by
  unfold maskedNonceStrongGame
  simp only [Probability.PMF.monad_bind_eq_bind]
  rw [PMF.bind_apply,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum;intro k
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [PMF.bind_apply,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum;intro g
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact NonceFilteredForger.one hash k g enc read inverse fallback a

theorem ideal (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (duf : UHF.EpsDUF (CarterWegman.dufParams p f h eps) H) (nonneg : 0≤eps)
    (fallback : NonceFilteredTrace.Item (NonceTagMachine.params p f) (ZMod (2^f.outLen))) (A : Machine 1) :
    let D := NoncePadFiltered.machine p f h eps H A
    outputsOne (PRF.prfExp f (PRF.idealFun f) D)≤ max (eps:ℝ) (1/((2^f.outLen:ℕ):ℝ)) := by
  intro D
  let m := NonceTagMachine.params p f
  let ph := CarterWegman.dufParams p f h eps
  let a := A.machine.runOracle A.time (NonceMAC.paramsWord m)
  let enc := CarterWegman.wordOf f.outLen
  let H' := NonceTagSecurity.hash p f h eps H
  let B := forger enc (NonceTagSecurity.read f.outLen) fallback a
  let U := Probability.PMF.uniformOfFintype (N m → ZMod (2^f.outLen))
  letI : NeZero ph.modulus := ⟨by change 2^f.outLen≠(0:ℕ);positivity⟩
  have major := nonceStrongGame_le_max (NonceHashHybrid.delta ph H duf nonneg) B
  rw [←bit,NoncePadIdealTable.view,CarterWegman.prob_true]
  have comparison := average (p:=m) (uniformWord h) U H' enc (NonceTagSecurity.read f.outLen)
    (NonceTagSecurity.inverse _) fallback a
  have bound := comparison.trans major
  refine (ENNReal.toReal_mono (by simp [NeZero.ne ph.modulus]) bound).trans_eq ?_
  rw [ENNReal.toReal_max (by simp) (by simp [NeZero.ne ph.modulus])]
  simp [ph,CarterWegman.dufParams,one_div,ENNReal.toReal_ofReal (by exact_mod_cast nonneg : (0:ℝ)≤eps)]

private theorem real_gap (x y z : ℝ) (ub : y≤z) : x≤|x-y|+z := by linarith [le_abs_self (x-y)]

private theorem empty_game (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (A : Machine 1)
    (empty : ¬Nonempty (Args p)) : prob (NonceMAC.forgeExp p I A) (·=true)=0 := by
  have reject (k : W) (s : List NonceMAC.Triple) (q : W) : NonceMAC.forgeryWins p I k s q=PMF.pure false := by
    unfold NonceMAC.forgeryWins
    cases eq : decodeArgs 3 q with
    | none => rfl
    | some xs =>
      rcases xs with _|⟨a,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try rfl
      dsimp only
      rw [if_neg (by rintro ⟨ha,hv,_⟩;exact empty ⟨⟨a,ha⟩,⟨v,hv⟩⟩)]
  simp [NonceMAC.forgeExp,reject,PMF.bind_const,CarterWegman.prob_true,PMF.pure_apply]

private theorem real_native (f : PRF.Params) (F : Impl PRF.sig) (D : Machine 1) :
    prob ((uniformWord f.keyLen).bind (fun j => (D.runWith (PRF.evalOracle f.inLen (PRF.eval f F j)) (PRF.paramsWord f) ()).map
      (fun z => MAC.Accepts z.1))) (·=true)=outputsOne (PRF.prfExp f (PRF.realFun f F) D) := by
  have law := bit (PRF.prfExp f (PRF.realFun f F) D)
  simpa only [PRF.prfExp,PRF.realFun,PMF.bind_map,PMF.map_bind,Function.comp_apply] using law

private theorem real_output (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ)
    (H : Impl UHF.sig) (F : Impl PRF.sig) (wf : PRF.WellFormed f F) (A : Machine 1) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    prob (NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A) (·=true)=outputsOne (PRF.prfExp f (PRF.realFun f F) D) := by
  intro p m D
  exact (congrArg (fun μ : PMF Bool => prob μ (·=true))
    (NoncePadFilteredGame.real bits h f lens eps H F wf A (PRF.paramsWord f)).symm).trans (real_native f F D)

theorem security (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ)
    (H : Impl UHF.sig) (F : Impl PRF.sig) (wf : PRF.WellFormed f F)
    (duf : UHF.EpsDUF (CarterWegman.dufParams (NonceTagSecurity.base bits h f lens) f h eps) H)
    (nonneg : 0≤eps) (A : Machine 1) :
    let p := NonceTagSecurity.base bits h f lens
    let m := NonceTagMachine.params p f
    let D := NoncePadFiltered.machine p f h eps H A
    prob (NonceMAC.forgeExp m (NonceTagMachine.system p f h eps H F) A) (·=true) ≤
      |outputsOne (PRF.prfExp f (PRF.realFun f F) D)-outputsOne (PRF.prfExp f (PRF.idealFun f) D)|+
        max (eps:ℝ) (1/((2^f.outLen:ℕ):ℝ)) := by
  intro p m D
  classical
  by_cases existsItem : Nonempty (NonceFilteredTrace.Item m (ZMod (2^f.outLen)))
  · rw [real_output bits h f lens eps H F wf A]
    exact real_gap _ _ _ (ideal p f h eps H duf nonneg existsItem.some A)
  · have empty : ¬Nonempty (Args m) := by rintro ⟨q⟩;exact existsItem ⟨q,0⟩
    rw [empty_game m _ A empty]
    exact add_nonneg (abs_nonneg _) ((by exact_mod_cast nonneg : (0:ℝ)≤eps).trans (le_max_left ..))
end Foundations.NoncePadConcreteBound

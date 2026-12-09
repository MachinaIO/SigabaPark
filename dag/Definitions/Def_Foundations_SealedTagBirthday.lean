import Definitions.Def_Foundations_RandomNonceOnline
import Definitions.Def_Foundations_SealedTagSelection

/-! Theorem 9.3, repeated random IVs. The sample list has one entry for
every possible machine query. The history, challenge output, private MAC
coins and a randomized terminal test are retained in the comparison. -/
namespace Foundations.SealedTagBirthday
open SigabaNeo Cslib Probability.PMF RandomNonceCollision SealedTagHybrid
abbrev Pair := RandomNonceOnline.Pair
abbrev Reader (v k : ℕ) := Pair v k → Fin 1 × W → StateT (List Seen) PMF W

noncomputable def saved {v k Q : ℕ} (R : Reader v k) (A : Machine 1) (w : W)
    (xs : Fin Q → Pair v k) :=
  (ProbOracleComp.runWith (OracleComp.withSampleList default R)
    (A.machine.runOracle A.time w) ([],List.ofFn xs)).map (fun r => (r.1,r.2.1))

noncomputable def online {v k : ℕ} (D : PMF (Pair v k)) (R : Reader v k) (A : Machine 1) (w : W) :=
  A.runWith (fun q s => D.bind fun z => R z q s) w []

theorem presample {v k : ℕ} (D : PMF (Pair v k)) (R : Reader v k) (A : Machine 1) (w : W) :
    (iid D A.time).bind (saved R A w) = online D R A w := by
  have h := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w).1.run_interpret_presample D default R []
  rw [PMF.bind_map] at h
  exact h

noncomputable def cipher (p : MAC.Params) (I : Impl MAC.sig) (key : W) (v k tagBits pick : ℕ) :
    Reader v k := fun z q seen =>
  let m := q.2
  if MAC.IsMsg p m then
    (MAC.sign p I key m).map fun t =>
      record (decide (seen.length = pick)) m (PRF.funWord z.1) t
        (OTP.xorWord (m++t) ((PRF.funWord z.2).take (m.length+tagBits))) seen
  else PMF.pure ([],seen)

noncomputable def table {v k : ℕ} (R : Reader v k) (A : Machine 1) (w : W) :=
  (uniformOfFintype (PRF.Funs v k)).bind fun f =>
    online ((uniformOfFintype (BitString v)).map fun x => (x,f x)) R A w

theorem risk {v k : ℕ} (R : Reader v k) (A : Machine 1) (w : W)
    (test : W × List Seen → PMF Bool) :
    |(((table R A w).bind test) true).toReal -
      (((online (uniformOfFintype (Pair v k)) R A w).bind test) true).toReal| ≤
        (A.time.choose 2 : ℝ)/2^v := by
  let obs := fun s : Nonces v A.time × Keys k A.time =>
    (saved R A w (RandomNonceOnline.zip s)).bind test
  have h := observe v k A.time obs
  have convert (D : PMF (Nonces v A.time × Keys k A.time)) :
      D.bind obs = (((D.map RandomNonceOnline.zip).bind (saved R A w)).bind test) := by
    simp [obs,PMF.bind_map,PMF.bind_bind]
  have real : (((joint v k A.time false).map RandomNonceOnline.zip).bind (saved R A w)) = table R A w := by
    rw [RandomNonceOnline.zip_real,PMF.bind_bind]
    simp only [presample,table]
  rw [convert,convert,real,RandomNonceOnline.zip_ideal,presample] at h
  exact h

theorem independent_step (p : MAC.Params) (I : Impl MAC.sig) (key : W) (v k t j : ℕ)
    (cap : ∀ m, MAC.IsMsg p m → m.length+t ≤ k) (q : Fin 1 × W) (s : List Seen) :
    (uniformOfFintype (Pair v k)).bind (fun z => cipher p I key v k t j z q s) =
      oracle p I key v t j false q s := by
  by_cases hm : MAC.IsMsg p q.2
  · rw [← uniformOfFintype_prod (BitString v) (BitString k)]
    simp only [cipher,oracle,hm,ite_true,Bool.false_and,Bool.false_eq_true,ite_false,PMF.bind_bind,PMF.bind_map]
    conv_rhs => rw [PMF.bind_comm]
    change _ = (((uniformOfFintype (BitString v)).map PRF.funWord).bind _)
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext x
    simp only [← PMF.bind_pure_comp,Function.comp_def]
    conv_lhs => rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext tag
    have h := BitString.uniformList_take (cap q.2 hm)
    change _ = (BitString.uniformList (q.2.length+t)).bind _
    rw [← h,PMF.bind_map]
    rw [BitString.uniformList,PMF.bind_map]
    rfl
  · simp [cipher,oracle,hm]

end Foundations.SealedTagBirthday

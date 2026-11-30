import Definitions.Def_Foundations_RandomNonceCollision
import Definitions.Def_Foundations_RandomNonceCipher
import CslibFrontier.Languages.Probabilistic.Presample

/-! Presampling all nonce/key pairs yields the explicit birthday hop for a
clocked adaptive CPA observer, including malformed queries. -/
namespace Foundations.RandomNonceOnline
open SigabaNeo Cslib Probability.PMF RandomNonceCollision
abbrev Pair (v k : ℕ) := BitString v × BitString k
abbrev Reader (v k : ℕ) := Pair v k → FreshNonceHybrid.Query → StateT Unit PMF (List Bool)

def zip {v k Q : ℕ} (s : Nonces v Q × Keys k Q) := fun i => (s.1 i,s.2 i)

theorem zip_real (v k Q : ℕ) :
    (joint v k Q false).map zip = (uniformOfFintype (PRF.Funs v k)).bind fun f =>
      iid ((uniformOfFintype (BitString v)).map fun z => (z,f z)) Q := by
  simp only [joint,Bool.false_eq_true,ite_false,scheduled,PMF.map_bind,PMF.map_comp,iid_map]
  simp only [←PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  rfl

theorem zip_ideal (v k Q : ℕ) : (joint v k Q true).map zip = iid (uniformOfFintype (Pair v k)) Q := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin Q) (fun _ => BitString v) (fun _ => BitString k)).symm
  change (joint v k Q true).map e = _
  simp only [joint,ite_true,iid_uniformOfFintype]
  rw [show ((uniformOfFintype (Nonces v Q)).bind fun xs =>
      (uniformOfFintype (Keys k Q)).map (xs,·)) = uniformOfFintype (Nonces v Q × Keys k Q) by
      simpa only [←PMF.bind_pure_comp] using uniformOfFintype_prod (Nonces v Q) (Keys k Q)]
  exact uniformOfFintype_map_equiv e

noncomputable def saved {v k Q : ℕ} (R : Reader v k) (A : Machine 1) (w : List Bool) (xs : Fin Q → Pair v k) :=
  (ProbOracleComp.runWith (OracleComp.withSampleList default R) (A.machine.runOracle A.time w) ((),List.ofFn xs)).map
    (fun r => (r.1,r.2.1))

noncomputable def online {v k : ℕ} (D : PMF (Pair v k)) (R : Reader v k) (A : Machine 1) (w : List Bool) :=
  A.runWith (fun q s => D.bind fun z => R z q s) w ()

theorem presample {v k : ℕ} (D : PMF (Pair v k)) (R : Reader v k) (A : Machine 1) (w : List Bool) :
    (iid D A.time).bind (saved R A w) = online D R A w := by
  have h := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w).1.run_interpret_presample D default R ()
  rw [PMF.bind_map] at h
  exact h

noncomputable def tableGame (v k : ℕ) (R : Reader v k) (A : Machine 1) (w : List Bool) :=
  (uniformOfFintype (PRF.Funs v k)).bind fun f => online ((uniformOfFintype (BitString v)).map fun z => (z,f z)) R A w

theorem online_bound (v k : ℕ) (R : Reader v k) (A : Machine 1) (w : List Bool) :
    |outputsOne (tableGame v k R A w)-outputsOne (online (uniformOfFintype (Pair v k)) R A w)| ≤
      (A.time.choose 2 : ℝ)/(2^v) := by
  let obs := fun s : Nonces v A.time × Keys k A.time => (saved R A w (zip s)).map fun r => decide (r.1=[true])
  have h := observe v k A.time obs
  have hit (D : PMF (Nonces v A.time × Keys k A.time)) :
      ((D.bind obs) true).toReal = outputsOne (((D.map zip).bind (saved R A w))) := by
    rw [PMF.bind_map]
    unfold obs
    change (((D.bind fun s => (saved R A w (zip s)).map (fun r => decide (r.1=[true]))) true).toReal) = _
    rw [←PMF.map_bind,outputsOne,prob,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 2
    ext r
    simp
  rw [hit,hit,zip_real,zip_ideal,PMF.bind_bind,presample] at h
  simpa only [tableGame,presample] using h

noncomputable def respond (p : Cipher.Params) (I : Impl Cipher.sig) (v k : ℕ) (b : Bool) : Reader v k := fun z q s =>
  match CPACipher.lorPair p b q.2 with
  | none => PMF.pure ([],s)
  | some m => (Cipher.enc p I (PRF.funWord z.2) m).map fun c => (encodeTuple [PRF.funWord z.1,c],s)

end Foundations.RandomNonceOnline

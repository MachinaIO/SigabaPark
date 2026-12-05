import Definitions.Def_Foundations_AdaptiveOTUnopened
import Definitions.Def_Foundations_PRFOutputBlocks

/-! The ideal OPRF uses one persistent random function for the database.
Restriction to distinct public item labels gives independent, fixed-width keys.
This identifies its full exposed-database experiment with the one-time AE
experiment even when the receiver obtains all other function evaluations. -/
namespace Foundations.AdaptiveOTSessions
open SigabaNeo Cslib

def words {n k : ℕ} (f : Fin n → Fin k → Bool) : Fin n → W := fun i => PRF.funWord (f i)

theorem independent (k n : ℕ) :
    (Probability.PMF.uniformOfFintype (Fin n → Fin k → Bool)).map words =
      draw n (fun _ => uniformWord k) := by
  induction n with
  | zero =>
    rw [draw]
    apply Glue.map_eq_pure_of_support
    intro f _
    funext i
    exact i.elim0
  | succ n ih =>
    rw [draw,← ih,← Probability.PMF.uniformOfFintype_map_equiv
      (Fin.consEquiv (fun _ : Fin (n+1) => Fin k → Bool)),
      PMF.map_comp,← Probability.PMF.uniformOfFintype_prod]
    change _ = ((Probability.PMF.uniformOfFintype (Fin k → Bool)).map PRF.funWord).bind _
    simp only [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    congr 1
    funext b
    congr 1
    funext f
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [words,Fin.consEquiv]

noncomputable def functionKeys {n l : ℕ} (k : ℕ) (e : Fin n ↪ (Fin l → Bool)) :=
  (Probability.PMF.uniformOfFintype (PRF.Funs l k)).map fun f => words (fun i => f (e i))

theorem keys_law {n l : ℕ} (k : ℕ) (e : Fin n ↪ (Fin l → Bool)) :
    functionKeys k e = draw n (fun _ => uniformWord k) := by
  rw [← independent]
  have hr := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Fin k → Bool) e
  unfold functionKeys
  rw [← hr,PMF.map_comp]
  rfl

noncomputable def functionView {n l : ℕ} (p : Cipher.Params) (I : Impl AE.sig)
    (e : Fin (n+1) ↪ (Fin l → Bool)) (m : W) (msgs : Fin n → W) :=
  (functionKeys p.keyLen e).bind fun ks =>
    (publish p I ks (Fin.cons m msgs)).map fun db =>
      Turing.MultiTapeTM.frame (db 0) ++ tailWord (fun i => ks i.succ) (fun i => db i.succ)

theorem function_bound {n l : ℕ} (p : Cipher.Params) (I : Impl AE.sig) (e : Fin (n+1) ↪ (Fin l → Bool))
    (hc : Cipher.SemanticallySecure p (cipher I)) (msgs : Fin n → W) (m v : W)
    (hm : Cipher.IsMsg p m) (hv : Cipher.IsMsg p v) (hl : m.length=v.length) (A : Machine) :
    |A.acceptProb (functionView p I e m msgs) - A.acceptProb (functionView p I e v msgs)| ≤
    Real.sqrt ((CipherFixedQuery.factor (cipher I) m.length : ℝ)*
      (testBudget (I.machine AE.Alg.enc).time (sideBound n p.keyLen (I.machine AE.Alg.enc).time)*A.cost)/2^p.secBits) := by
  simpa only [functionView,keys_law,exposed] using exposed_bound p I hc msgs m v hm hv hl A

end Foundations.AdaptiveOTSessions

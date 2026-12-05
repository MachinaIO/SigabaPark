import Definitions.Def_Foundations_PKEPublicComparison
import Definitions.Def_Foundations_AE
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! Boneh–Shoup §11.6.4, pp. 456–457. Encrypt the database once with independent
encryption coins under the PRF-derived item keys. A receiver may reuse an index
or choose it from the ciphertexts and earlier decrypted replies. The session
replacement bound permits a history-dependent kernel at every round. -/
namespace Foundations.AdaptiveOTSessions
open SigabaNeo Cslib
open scoped ENNReal
abbrev W := List Bool
abbrev Transcript := List W
variable {n : ℕ}
noncomputable def draw : (N : ℕ) → (Fin N → PMF W) → PMF (Fin N → W)
  | 0,_ => PMF.pure Fin.elim0
  | N+1,f => (f 0).bind fun a => (draw N (fun i => f i.succ)).map (Fin.cons a)

theorem draw_support (N : ℕ) (f : Fin N → PMF W) (v : Fin N → W) (hv : v ∈ (draw N f).support) :
    ∀ i, v i ∈ (f i).support := by
  induction N with
  | zero => exact fun i => i.elim0
  | succ N ih =>
    obtain ⟨a,ha,ht⟩ := (PMF.mem_support_bind_iff ..).mp hv
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact Fin.cases ha (ih _ u hu)

noncomputable def publish (p : Cipher.Params) (I : Impl AE.sig) (key msg : Fin n → W) :=
  draw n (fun i => AE.enc p I (key i) (msg i))

noncomputable def lookup (p : Cipher.Params) (I : Impl AE.sig) (get : Fin n → PMF W)
    (db : Fin n → W) (i : Fin n) :=
  (get i).bind fun k => (AE.dec p I k (db i)).map Prod.snd

theorem correct_item (p : Cipher.Params) (I : Impl AE.sig) (hc : AE.Correct p I)
    (key msg db : Fin n → W) (get : Fin n → PMF W) (i : Fin n)
    (hd : db ∈ (publish p I key msg).support) (hk : (key i).length=p.keyLen)
    (hm : Cipher.IsMsg p (msg i)) (ho : get i=PMF.pure (key i)) :
    lookup p I get db i = PMF.pure (msg i) := by
  have hi := draw_support n _ db hd i
  have h := ElGamal.eq_pure_of_apply_eq_one (hc _ _ hk hm)
  unfold AE.decryptLaw at h
  rw [lookup,ho,PMF.pure_bind]
  apply Glue.map_eq_pure_of_support
  intro r hr
  have hz := (PMF.mem_support_bind_iff ..).mpr ⟨_,hi,hr⟩
  rw [h,PMF.mem_support_pure_iff] at hz
  exact congrArg Prod.snd hz

noncomputable def play {X : Type} (request : X → PMF (Fin n)) (answer : Fin n → PMF W)
    (advance : X → Fin n → W → X) : ℕ → X → PMF X
  | 0,x => PMF.pure x
  | t+1,x => (request x).bind fun i => (answer i).bind fun m => play request answer advance t (advance x i m)

theorem correct_adaptive (p : Cipher.Params) (I : Impl AE.sig) (hc : AE.Correct p I)
    (key msg : Fin n → W) (get : Fin n → PMF W)
    (hk : ∀ i, (key i).length=p.keyLen) (hm : ∀ i, Cipher.IsMsg p (msg i))
    (ho : ∀ i, get i=PMF.pure (key i)) {X : Type}
    (request : (Fin n → W) → X → PMF (Fin n)) (advance : X → Fin n → W → X) (t : ℕ) (x : X) :
    (publish p I key msg).bind (fun db => play (request db) (lookup p I get db) advance t x) =
    (publish p I key msg).bind (fun db => play (request db) (fun i => PMF.pure (msg i)) advance t x) := by
  apply Probability.PMF.bind_congr_on_support
  intro db hd
  rw [show lookup p I get db = (fun i => PMF.pure (msg i)) from funext fun i =>
    correct_item p I hc key msg db get i hd (hk i) (hm i) (ho i)]

noncomputable def sessions {X : Type} (step : X → PMF X) : ℕ → X → PMF X
  | 0,x => PMF.pure x
  | t+1,x => (step x).bind (sessions step t)

theorem adaptive_loss {X : Type} (real ideal : X → PMF X) (ε : ℝ≥0∞)
    (h : ∀ x, Probability.CloseTo (real x) (ideal x) ε) (t : ℕ) (x : X) :
    Probability.CloseTo (sessions real t x) (sessions ideal t x) (t*ε) := by
  induction t generalizing x with
  | zero => simpa [sessions] using Probability.CloseTo.refl (PMF.pure x)
  | succ t ih =>
    simpa only [sessions,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using
      (h x).bind (fun x' _ => ih x')

end Foundations.AdaptiveOTSessions

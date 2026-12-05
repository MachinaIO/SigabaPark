import Definitions.Def_Foundations_OTMaliciousSender

/-! A two-message OPRF session against a stateful malicious sender. The receiver
retains its private first-round output while the sender sees only the request.
The sender's retained view determines both its response and the ciphertext.
The correct-or-random assumption compares the actual key and view jointly. -/
namespace Foundations.OTProtocolSessions
open SigabaNeo Cslib OTMaliciousSender AdaptiveOTSessions
open scoped ENNReal

structure Receiver where
  start : Machine
  finish : Machine

structure Sender where
  respond : Machine

noncomputable def transcript (R : Receiver) (S : Sender) (index aux : List Bool) :=
  (R.start.run index).bind fun coins =>
  (S.respond.run (encodeTuple [aux,(decodeTuple 2 coins).getD 0 []])).bind fun view =>
  (R.finish.run (encodeTuple [index,coins,(decodeTuple 2 view).getD 0 []])).map (Prod.mk view)

def erase (r : List Bool × Bool × List Bool) := (r.1,r.2.2)

noncomputable def decrypt (p : Cipher.Params) (I : Impl AE.sig) (ct : List Bool → List Bool)
    (r : List Bool × List Bool) := (AE.dec p I r.2 (ct r.1)).map fun out => (r.1,result p out)

theorem sender_sessions {X : Type} (R : Receiver) (S : Sender)
    (index aux key : X → List Bool) (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I)
    (ct : X → List Bool → List Bool) (L : ℕ) (hl : ∀ x v,(ct x v).length≤L)
    (choices : X → PMF (List Bool × Bool)) (ε : ℝ≥0∞)
    (hs : ∀ x, Probability.CloseTo (transcript R S (index x) (aux x))
      ((keyLaw p (key x) (choices x)).map erase) ε)
    (advance : X → List Bool × Option (List Bool) → PMF X) (T : ℕ) (x : X) :
    Probability.CloseTo
      (sessions (fun x => ((transcript R S (index x) (aux x)).bind (decrypt p I (ct x))).bind (advance x)) T x)
      (sessions (fun x => (ideal p I (key x) (ct x) (choices x)).bind (advance x)) T x)
      (T*(ε+failure p L)) := by
  apply adaptive_loss
  intro y
  apply Probability.CloseTo.bind_left
  apply ((hs y).bind_left (decrypt p I (ct y))).trans
  rw [PMF.bind_map]
  have h := session p I hi (ct y) L (hl y) (key y) (choices y) _ 0
    (Probability.CloseTo.refl _)
  rw [show decrypt p I (ct y) ∘ erase = delivered p I (ct y) from by funext r; rfl]
  simpa only [zero_add] using h


structure ReceiverAttack where
  first : Machine
  next : Machine

noncomputable def receiverStep (A : ReceiverAttack) (honest : Machine) (secret history : List Bool) :=
  (A.first.run history).bind fun privateState =>
  (honest.run (encodeTuple [secret,(decodeTuple 2 privateState).getD 0 []])).bind fun answer =>
  A.next.run (encodeTuple [history,privateState,answer])

structure ReceiverSimulator (n : ℕ) where
  first : Machine
  select : List Bool → Option (Fin n)
  next : Machine

noncomputable def idealStep {n : ℕ} (S : ReceiverSimulator n) (get : Fin n → List Bool)
    (history : List Bool) :=
  (S.first.run history).bind fun coins =>
    let picked := S.select coins
    let response := picked.map get
    (S.next.run (encodeTuple ([history,coins] ++ response.toList))).map fun h => (h,picked)

noncomputable def logged {n : ℕ} (S : ReceiverSimulator n) (get : Fin n → List Bool) :
    ℕ → List Bool → PMF (List Bool × List (Fin n))
  | 0,h => PMF.pure (h,[])
  | t+1,h => (idealStep S get h).bind fun a =>
      (logged S get t a.1).map fun z => (z.1,a.2.toList ++ z.2)

theorem log_length {n : ℕ} (S : ReceiverSimulator n) (get : Fin n → List Bool)
    (t : ℕ) (h : List Bool) (z) (hz : z∈(logged S get t h).support) : z.2.length≤t := by
  induction t generalizing h z with
  | zero =>
    have hzero : z = (h,[]) := (PMF.mem_support_pure_iff ..).mp hz
    simp [hzero]
  | succ t ih =>
    obtain ⟨a,_,hstep⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hstep
    have hh := ih a.1 w hw
    cases a.2 <;> simp_all <;> omega

theorem erase_log {n : ℕ} (S : ReceiverSimulator n) (get : Fin n → List Bool) (t : ℕ) (h : List Bool) :
    (logged S get t h).map Prod.fst = sessions (fun s => (idealStep S get s).map Prod.fst) t h := by
  induction t generalizing h with
  | zero => simp [logged,sessions,PMF.pure_map]
  | succ t ih =>
    simp only [logged,sessions,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun a => ih a.1)

theorem receiver_sessions {n : ℕ} (A : ReceiverAttack) (honest : Machine) (secret : List Bool)
    (S : ReceiverSimulator n) (get : Fin n → List Bool) (ε : ℝ≥0∞)
    (hs : ∀ h, Probability.CloseTo (receiverStep A honest secret h) ((idealStep S get h).map Prod.fst) ε)
    (t : ℕ) (history : List Bool) :
    Probability.CloseTo (sessions (receiverStep A honest secret) t history)
        ((logged S get t history).map Prod.fst) (t*ε) ∧
      ∀ z∈(logged S get t history).support, z.2.length≤t := by
  rw [erase_log]
  exact ⟨adaptive_loss _ _ ε hs t history,log_length S get t history⟩

end Foundations.OTProtocolSessions

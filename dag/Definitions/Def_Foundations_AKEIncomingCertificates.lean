import Definitions.Def_Foundations_AKECAInteraction

/-! # The CA candidate on the actual AKE1 delivery port
The candidate is recovered from the session role and nested wire frames before
processing the delivery. Every field of its certified payload fits inside the
adversary query. Consequently certBound g A.time covers the CA terminal
submission as well as registrations, even for attacker-selected public keys.
-/
namespace Foundations.AKEIncomingCertificates
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains AKERegistrationDomains

noncomputable def parsed (right : Bool) (w : W) : Option Cert :=
  if right then (firstOf w).map (·.cert) else (replyOf w).map (·.cert)

noncomputable def incoming (q : Fin 7 × W) (s : State) : Option Cert := do
  if q.1≠3 then none else
  let args ← decodeArgs 2 q.2
  match args with
  | [idx,msg] =>
    if idx≠unary idx.length then none else
    let st ← s.sessions[idx.length]?
    parsed st.right msg
  | _ => none

def Fits (u : Public) (T : ℕ) := u.id.length≤T ∧ u.ek.length≤T ∧ u.vk.length≤T

private theorem certFields (w : W) (c : Cert) (h : certOf w=some c) : Fits c.owner w.length := by
  unfold certOf at h
  cases eq : decodeArgs 4 w with
  | none => simp [eq] at h
  | some xs =>
    simp only [eq,bind,Option.bind] at h
    split at h
    next id ek vk stamp =>
      cases h
      exact ⟨field eq (by simp),field eq (by simp),field eq (by simp)⟩
    next => contradiction

private theorem grow (u : Public) {a b : ℕ} (h : Fits u a) (le : a≤b) : Fits u b :=
  ⟨h.1.trans le,h.2.1.trans le,h.2.2.trans le⟩

theorem parsed_fields (r : Bool) (w : W) (c : Cert) (h : parsed r w=some c) : Fits c.owner w.length := by
  cases r
  · simp only [parsed,Bool.false_eq_true,ite_false,Option.map_eq_some_iff] at h
    obtain ⟨x,hx,rfl⟩ := h
    unfold replyOf at hx
    cases e : decodeArgs 3 w with
    | none => simp [e] at hx
    | some xs =>
      simp only [e,bind,Option.bind] at hx
      split at hx
      next a b cw =>
        cases ec : certOf cw with
        | none => simp [ec] at hx
        | some z => simp [ec] at hx;subst x; exact grow _ (certFields cw z ec) (field e (by simp))
      next => contradiction
  · simp only [parsed,ite_true,Option.map_eq_some_iff] at h
    obtain ⟨x,hx,rfl⟩ := h
    unfold firstOf at hx
    cases e : decodeArgs 2 w with
    | none => simp [e] at hx
    | some xs =>
      simp only [e,bind,Option.bind] at hx
      split at hx
      next nonce cw =>
        cases ec : certOf cw with
        | none => simp [ec] at hx
        | some z => simp [ec] at hx;subst x; exact grow _ (certFields cw z ec) (field e (by simp))
      next => contradiction

theorem domain (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (q : Fin 7 × W) (s : State) (c : Cert) (hw : q.2.length≤A.time) (hit : incoming q s=some c) :
    Signature.IsMsg g.a (payload c.owner) := by
  unfold incoming at hit
  split at hit
  next => contradiction
  next =>
    cases e : decodeArgs 2 q.2 with
    | none => simp [e] at hit
    | some xs =>
      simp only [e,bind,Option.bind] at hit
      split at hit
      next idx msg =>
        split at hit
        next => contradiction
        next =>
          cases get : s.sessions[idx.length]? with
          | none => simp [get] at hit
          | some st =>
            have h : parsed st.right msg=some c := by simpa [get] using hit
            obtain ⟨id,ek,vk⟩ := grow _ (parsed_fields _ _ _ h) ((field e (by simp)).trans hw)
            exact AKEMessageDomains.bounded_certificate _ _ _ _ _ id (ek.trans (Nat.le_max_left ..))
              (vk.trans (Nat.le_max_left ..)) cover
      next => contradiction

end Foundations.AKEIncomingCertificates

import Definitions.Def_Foundations_NonceRouteHandler

namespace Foundations.NonceRouteTransition
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing NonceSealTape NonceRouteHandler
abbrev Wd := List Bool

noncomputable def choice (p : AEAD.Params) (T : ℕ) (used : List Wd) (q : Wd) : Option (Wd × Wd × Wd × Wd) :=
  match decodeArgs 4 q with
  | some [l,r,d,iv] =>
    if used.length<T ∧ AEAD.IsMsg p l ∧ AEAD.IsMsg p r ∧ l.length=r.length ∧ AEAD.IsAD p d ∧
        iv.length=p.nonceLen ∧ iv ∉ used then some (l,r,d,iv) else none
  | _ => none

theorem plan_choice (p : AEAD.Params) (T : ℕ) (used : List Wd) (q : Wd) :
    NonceRoutePlan.plan p T used q = match choice p T used q with
      | some (l,r,d,iv) => (encodeTuple [l,r,iv],encodeTuple [[true],d,iv,encodeTuple (iv::used)])
      | none => ([],encodeTuple [[],[],[],encodeTuple used]) := by
  unfold choice NonceRoutePlan.plan
  cases e : decodeArgs 4 q with
  | none => rfl
  | some xs =>
    rcases xs with _ | ⟨l, _ | ⟨r, _ | ⟨d, _ | ⟨iv, _ | ⟨v,vs⟩⟩⟩⟩⟩ <;> try rfl
    dsimp only
    split <;> rfl

theorem fields (p : AEAD.Params) (T : ℕ) (used : List Wd) (q l r d iv : Wd)
    (h : choice p T used q = some (l,r,d,iv)) :
    q=encodeTuple [l,r,d,iv] ∧ used.length<T ∧ iv.length=p.nonceLen := by
  unfold choice at h
  split at h
  · rename_i x y a n eq
    split at h
    · rename_i hg
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (by simpa using h : x=l ∧ y=r ∧ a=d ∧ n=iv)
      exact ⟨(EtM.decodeArgs_some eq).2.symm,hg.1,hg.2.2.2.2.2.1⟩
    · contradiction
  · contradiction

noncomputable def joint {σ : Type} (p : AEAD.Params) (T : ℕ) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (km : Wd) (O : Fin 1 × Wd → StateT σ PMF Wd)
    (q : Fin 1 × Wd) (s : List Wd × σ) : PMF (Wd × List Wd × σ) :=
  match choice p T s.1 q.2 with
  | none => PMF.pure ([],s)
  | some (l,r,d,iv) =>
    (O (0,encodeTuple [l,r,iv]) s.2).bind fun z =>
      (NonceMAC.sign M J km (encodeTuple [z.1,d]) iv).map fun t => (encodeTuple [z.1,t],iv::s.1,z.2)

theorem handler_law {σ : Type} (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (km : Wd) (O : Fin 1 × Wd → StateT σ PMF Wd)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (empty : ∀ u, O (0,[]) u = PMF.pure ([],u)) (q : Wd) (used : List Wd)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hu : ∀ w ∈ used,w.length=p.nonceLen) :
    Relay.FwdRuns O (handler p T R M J km) (Inline.layout q [] (encodeTuple used))
      (fun u => (joint p T M J km O (0,q) (used,u)).map
        fun r => (Inline.layout q r.1 (encodeTuple r.2.1),r.2.2)) := by
  let n := scale p T R M J km
  have hT : T+1 ≤ n := by dsimp [n,scale,NonceRoutePrivacy.span]; omega
  have storage (us : List Wd) (h : us.length ≤ T) (h' : ∀ w ∈ us,w.length=p.nonceLen) :
      (encodeTuple us).length ≤ n := by
    have e := (NonceRouteMachine.storage _ _ h').le.trans (Nat.mul_le_mul_right _ h)
    dsimp [n,scale,NonceRoutePrivacy.span,NonceRouteMachine.capacity] at *; omega
  have hp := plan_choice p T used q
  cases e : choice p T used q with
  | none =>
    rw [e] at hp
    have h := transaction O p T R M J km q used [] [] [] [] (encodeTuple used)
      hq ht hu hp (by simp) (by simp) (by simp) (by simp) (storage _ ht hu)
    convert h using 1
    funext u
    simp [joint,e,empty,outcome,hd,PMF.map_comp,Function.comp_def]
    exact (PMF.map_const ..).symm
  | some z =>
    obtain ⟨l,r,d,iv⟩ := z
    rw [e] at hp
    obtain ⟨eq,room,hlen⟩ := fields _ _ _ _ _ _ _ _ e
    have hw := hq
    rw [eq] at hw
    simp [GGM.length_encodeTuple'] at hw
    have hlog := storage (iv::used) (by simp; omega) (by simpa using And.intro hlen hu)
    have h := transaction O p T R M J km q used (encodeTuple [l,r,iv]) [true] d iv (encodeTuple (iv::used))
      hq ht hu hp (by simp [GGM.length_encodeTuple']; change _ ≤ 8*(n+1); omega)
      (by change 1≤n; omega) (by change _ ≤ n; omega) (by change _ ≤ n; omega) hlog
    convert h using 1
    funext u
    simp only [joint,e,PMF.map_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro z hz
    simp [List.take_of_length_le (hR _ _ z hz),outcome,hd,PMF.map_comp,Function.comp_def]

end Foundations.NonceRouteTransition

import Definitions.Def_Foundations_NonceIntegrityHandler

namespace Foundations.NonceIntegrityTransition
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing NonceSealTape NonceIntegrityHandler

noncomputable def joint {σ : Type} (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params)
    (I : Impl NonceCipher.sig) (ke : W) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (s : List W × σ) : PMF (W × List W × σ) :=
  match NonceIntegrityPlan.choice p T s.1 q.2 with
  | none => PMF.pure ([],s)
  | some (m,d,iv) => (NonceCipher.enc E I ke m iv).bind fun c =>
    (O (0,encodeTuple [encodeTuple [c,d],iv]) s.2).map fun z => (encodeTuple [c,z.1],iv::s.1,z.2)

theorem cipher_pure (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke m iv : W) :
    ∃ c, NonceCipher.enc E I ke m iv = PMF.pure c := by
  obtain ⟨w,hw⟩ := CarterWegmanPoly.run_pure (I.machine NonceCipher.Alg.enc) (I.deterministic _ rfl)
    (encodeTuple [NonceCipher.paramsWord E,ke,m,iv])
  refine ⟨StreamCipher.dec1 w,?_⟩
  unfold NonceCipher.enc
  rw [Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map]

theorem handler_law {σ : Type} (p : AEAD.Params) (T R : ℕ) (E : NonceCipher.Params)
    (I : Impl NonceCipher.sig) (ke : W) (O : Fin 1 × W → StateT σ PMF W)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (empty : ∀ u, O (0,[]) u = PMF.pure ([],u)) (q : W) (used : List W)
    (hq : q.length ≤ T) (ht : used.length ≤ T) (hu : ∀ w ∈ used,w.length=p.nonceLen) :
    Relay.FwdRuns O (handler p T R E I ke) (Inline.layout q [] (encodeTuple used))
      (fun u => (joint p T E I ke O (0,q) (used,u)).map
        fun r => (Inline.layout q r.1 (encodeTuple r.2.1),r.2.2)) := by
  let n := scale p T R E I ke
  have hT : T+1 ≤ n := by dsimp [n,scale,NonceIntegrityRequest.scale,NonceRoutePrivacy.span]; omega
  have hI : (I.machine NonceCipher.Alg.enc).time ≤ n := by dsimp [n,scale,NonceIntegrityRequest.scale]; omega
  have storage (us : List W) (h : us.length ≤ T) (h' : ∀ w ∈ us,w.length=p.nonceLen) :
      (encodeTuple us).length ≤ n := by
    have e := (NonceRouteMachine.storage _ _ h').le.trans (Nat.mul_le_mul_right _ h)
    dsimp [n,scale,NonceIntegrityRequest.scale,NonceRoutePrivacy.span,NonceRouteMachine.capacity] at *; omega
  have hp := NonceIntegrityRequest.run p T E I ke used q hq ht hu
  cases e : NonceIntegrityPlan.choice p T used q with
  | none =>
    rw [e] at hp
    have h := transaction O p T R E I ke q _ [] [] [] (encodeTuple used)
      hq (storage _ ht hu) hp (by simp) (by simp) (by simp) (storage _ ht hu)
    convert h using 1
    funext u
    simp [joint,e,empty,hd]
  | some z =>
    obtain ⟨m,d,iv⟩ := z
    obtain ⟨c,hc⟩ := cipher_pure E I ke m iv
    have hmem : c ∈ (NonceCipher.enc E I ke m iv).support := by simp [hc]
    have hlen := (ElGamalR.length_out1_le I NonceCipher.Alg.enc _ _ c hmem).trans hI
    rw [e] at hp
    simp only [hc,PMF.pure_map] at hp
    obtain ⟨eq,room,hiv⟩ := NonceIntegrityPlan.fields _ _ _ _ _ _ _ e
    rw [eq] at hq
    have hw := hq
    simp [GGM.length_encodeTuple'] at hw
    have hlog := storage (iv::used) (by simp; omega) (by simpa using And.intro hiv hu)
    have h := transaction O p T R E I ke q _ (encodeTuple [encodeTuple [c,d],iv]) [true] c (encodeTuple (iv::used))
      (eq ▸ hq) (storage _ ht hu) hp (by simp [GGM.length_encodeTuple']; change _ ≤ 16*(n+1); omega)
      (by change 1≤n; omega) hlen hlog
    convert h using 1
    funext u
    simp only [joint,e,hc,PMF.pure_bind,PMF.map_comp]
    rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro z hz
    simp [Function.comp_def,List.take_of_length_le (hR _ _ z hz),hd]

end Foundations.NonceIntegrityTransition

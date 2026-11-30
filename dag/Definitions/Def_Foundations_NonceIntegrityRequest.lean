import Definitions.Def_Foundations_NonceIntegrityPlan

namespace Foundations.NonceIntegrityRequest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing NonceSealTape

def scale (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : W) :=
  NonceRoutePrivacy.span p T + (NonceCipher.paramsWord E).length + ke.length +
    (I.machine NonceCipher.Alg.enc).time + 1
noncomputable def machine (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : W) :=
  let n := scale p T E I ke
  Carry.carry (NonceIntegrityPlan.pack p T) (NonceRouteCipher.machine n E I ke)
    (NonceRouteSelect.machine (width n)) (width n)

def packet (c d iv log : W) := encodeTuple [encodeTuple [encodeTuple [c,d],iv],encodeTuple [[true],c,log]]
def dummy (log : W) := encodeTuple [[],encodeTuple [[],[],log]]

private theorem stage (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke x arg flag st : W) (hp : (NonceIntegrityPlan.pack p T).run x = PMF.pure (encodeTuple [arg,flag,st]))
    (hb : (encodeTuple [arg,flag,st]).length ≤ width (scale p T E I ke)) :
    (machine p T E I ke).run x = ((NonceRouteCipher.machine (scale p T E I ke) E I ke).run arg).bind
      (fun w => (NonceRouteSelect.machine (width (scale p T E I ke))).run (encodeTuple [w,flag,st])) :=
  Carry.run_carry_tuple _ _ _ _ _ _ [flag,st] hp hb

private theorem bind_packet (μ σ : PMF W) (f g : W → W) (post : W → PMF W)
    (h : σ=μ.map f) (k : ∀ c ∈ μ.support, post (f c) = PMF.pure (g c)) :
    σ.bind post = μ.map g := by
  rw [h,PMF.bind_map,← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ k

private theorem process (n : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke m d iv log flag st : W)
    (hm : m.length≤n) (hd : d.length≤n) (hv : iv.length≤n) (hl : log.length≤n)
    (hf : flag.length≤1) (hs : st.length≤n)
    (hp : (NonceCipher.paramsWord E).length≤n) (hk : ke.length≤n) (hi : (I.machine NonceCipher.Alg.enc).time≤n) :
    ((NonceRouteCipher.machine n E I ke).run (encodeTuple [m,d,iv,log])).bind
      (fun w => (NonceRouteSelect.machine (width n)).run (encodeTuple [w,flag,st])) =
      (NonceCipher.enc E I ke m iv).map (fun c => if Tape.hd flag then packet c d iv log else dummy st) := by
  apply bind_packet (NonceCipher.enc E I ke m iv) _ (fun c =>
    encodeTuple [encodeTuple [encodeTuple [c,d],iv],encodeTuple [[true],c,log]]) _ _
    (NonceRouteCipher.law n E I ke m d iv log hm hd hv hl hp hk hi)
  intro c hc
  have hlen := (ElGamalR.length_out1_le I NonceCipher.Alg.enc _ _ c hc).trans hi
  have hh : (encodeTuple [encodeTuple [encodeTuple [c,d],iv],encodeTuple [[true],c,log]]).length≤width n := by simp [GGM.length_encodeTuple',width]; omega
  exact NonceRouteSelect.law (width n) _ flag st hh (by unfold width; omega) (by unfold width; omega)

theorem run (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : W)
    (used : List W) (q : W) (hq : q.length≤T) (ht : used.length≤T) (hu : ∀ w ∈ used,w.length=p.nonceLen) :
    (machine p T E I ke).run (encodeTuple [encodeTuple used,q]) =
    match NonceIntegrityPlan.choice p T used q with
    | some (m,d,iv) => (NonceCipher.enc E I ke m iv).map (fun c => packet c d iv (encodeTuple (iv::used)))
    | none => PMF.pure (dummy (encodeTuple used)) := by
  let n := scale p T E I ke
  have hs (us : List W) (h₁ : us.length≤T) (h₂ : ∀ w ∈ us,w.length=p.nonceLen) : (encodeTuple us).length ≤ n := by
    have hh := (NonceRouteMachine.storage _ _ h₂).le.trans (Nat.mul_le_mul_right _ h₁)
    dsimp [n,scale,NonceRoutePrivacy.span,NonceRouteMachine.capacity]; omega
  have hp : (NonceCipher.paramsWord E).length ≤ n := by dsimp [n,scale]; omega
  have hk : ke.length ≤ n := by dsimp [n,scale]; omega
  have hi : (I.machine NonceCipher.Alg.enc).time ≤ n := by dsimp [n,scale]; omega
  have hT : T ≤ n := by dsimp [n,scale,NonceRoutePrivacy.span]; omega
  have pre := NonceIntegrityPlan.pack_run p T used q hq ht hu
  have bound (a b c s f st : W) (ha : a.length≤n) (hb : b.length≤n) (hc : c.length≤n)
      (hs : s.length≤n) (hf : f.length≤1) (ht : st.length≤n) :
      (encodeTuple [encodeTuple [a,b,c,s],f,st]).length ≤ width n := by simp [GGM.length_encodeTuple',width]; omega
  cases e : NonceIntegrityPlan.choice p T used q with
  | none =>
    rw [e] at pre
    have hst := hs used ht hu
    have h := stage p T E I ke _ _ [] _ pre (bound [] [] [] [] [] _ (by simp) (by simp) (by simp) (by simp) (by simp) hst)
    rw [h,process n E I ke [] [] [] [] [] _ (by simp) (by simp) (by simp) (by simp) (by simp) hst hp hk hi]
    exact PMF.map_const _ _
  | some z =>
    obtain ⟨m,d,iv⟩ := z
    rw [e] at pre
    obtain ⟨eq,room,hiv⟩ := NonceIntegrityPlan.fields _ _ _ _ _ _ _ e
    have hlog := hs (iv::used) (by simp; omega) (by simpa using And.intro hiv hu)
    rw [eq] at hq
    simp [GGM.length_encodeTuple'] at hq
    have hm : m.length≤n := by omega
    have hd : d.length≤n := by omega
    have hv : iv.length≤n := by omega
    have h := stage p T E I ke _ _ [true] [] pre (bound _ _ _ _ [true] [] hm hd hv hlog (by simp) (by simp))
    rw [h,process n E I ke m d iv _ [true] [] hm hd hv hlog (by simp) (by simp) hp hk hi]
    rfl

def budget (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : W) :=
  let n := scale p T E I ke
  250000000000 * NonceIntegrityPlan.budget p T * glueBudget (width n) * Carry.onFirstFactor (width n) *
    NonceRouteCipher.budget n (I.machine NonceCipher.Alg.enc).cost

theorem cost (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (ke : W) :
    (machine p T E I ke).cost ≤ budget p T E I ke := by
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor budget
  dsimp only
  gcongr
  · exact NonceIntegrityPlan.cost ..
  · exact NonceRouteSelect.cost _
  · apply NonceRouteCipher.cost <;> unfold scale <;> omega

end Foundations.NonceIntegrityRequest

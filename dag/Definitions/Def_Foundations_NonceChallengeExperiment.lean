import Definitions.Def_Foundations_NonceChallengeAdaptive
import Definitions.Def_Foundations_NonceDerivedReduction

namespace Foundations.NonceChallengeExperiment
open SigabaNeo Cslib Turing Probability.PMF NonceSealTape NonceChallengeWire NonceChallengeExchange
open NonceDerivedCipher (nonce)

abbrev Idx (p : NonceCipher.Params) := Fin (2^p.nonceLen)

def liftState (p : NonceCipher.Params) (us : List (Idx p)) : List W × Unit :=
  (us.map (nonce p.nonceLen),())

noncomputable def capped (p : NonceCipher.Params) (T : ℕ) (b : Bool) (ans : Idx p → W → PMF W)
    (q : Fin 1 × W) (us : List (Idx p)) :=
  if us.length<T then FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b) ans q us else PMF.pure ([],us)

theorem exact_cap (p : NonceCipher.Params) (b : Bool) (ans : Idx p → W → PMF W)
    (A : Machine 1) (x : W) :
    A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b) ans) x [] =
      A.runWith (capped p A.time b ans) x [] := by
  apply PKE.runWith_congr_budget _ _ List.length A.time (by intro q s h;simp [capped,h]) _
    ((MultiTapePTM.query_bounds_runOracle A.machine A.time x).1.of_le (fun _ => le_rfl)) [] (by simp)
  intro q s z hz
  unfold FreshNonceHybrid.handler at hz
  split at hz
  · simpa using (congrArg (fun y : W × List (Idx p) => y.2.length) ((PMF.mem_support_pure_iff ..).mp hz)).le.trans (Nat.le_succ _)
  · split at hz
    · simpa using (congrArg (fun y : W × List (Idx p) => y.2.length) ((PMF.mem_support_pure_iff ..).mp hz)).le.trans (Nat.le_succ _)
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      simp

/-- The host can sample on a rejected request, including at nonce width zero. -/
theorem reject (E : Cipher.Params) (J : Impl Cipher.sig) (R : ℕ) (key : Bool)
    (O : Fin 1 × W → StateT Unit PMF W) (us : List W) :
    (O (0,[]) ()).bind (fun z =>
      (answer key E J ⟨[],[],[],us⟩ (z.1.take R)).map fun w => (w,us,z.2)) =
      PMF.pure (([] : W),us,()) := by
  have unitEq (z : W × Unit) : z.2=() := Subsingleton.elim ..
  cases key <;> simp [unitEq,← PMF.bind_pure_comp,answer,NonceChallengeReply.publish,PMF.map_comp,Function.comp_def]

theorem step (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (T R : ℕ) (key side b : Bool) (O : Fin 1 × W → StateT Unit PMF W) (ans : Idx p → W → PMF W)
    (legal : ∀ l r iv : W, NonceCipher.IsMsg p l → l.length=r.length → iv.length=p.nonceLen →
      ∀ us : List W, let i := BitString.equivFin p.nonceLen (PRF.wordFun p.nonceLen iv)
        let req := Request.mk (if key then iv else encodeTuple [l,r]) [true] (if side then r else l) (iv::us)
        (O (0,req.host) ()).bind (fun z => (answer key E J req (z.1.take R)).map fun w => (w,iv::us,z.2)) =
          (ans i (if b then r else l)).map (fun w => (w,iv::us,())))
    (q : Fin 1 × W) (us : List (Idx p)) :
    (capped p T b ans q us).map (fun z => (z.1,liftState p z.2)) =
      joint p E J T R key side O q (liftState p us) := by
  let ws := us.map (nonce p.nonceLen)
  have reject' := reject E J R key O ws
  have rejectEq : (PMF.pure (([] : W),us)).map (fun z => (z.1,liftState p z.2)) =
      (O (0,[]) ()).bind (fun z =>
        (answer key E J ⟨[],[],[],ws⟩ (z.1.take R)).map fun w => (w,ws,z.2)) := by
    rw [reject',PMF.pure_map];rfl
  rcases eq : decodeArgs 3 q.2 with _ | ⟨_ | ⟨l,_ | ⟨r,_ | ⟨iv,_ | ⟨w,rest⟩⟩⟩⟩⟩ <;>
    simp only [capped,FreshNonceHybrid.handler,NonceCounterSchedule.Game.parse,joint,plan,liftState,eq,List.length_map] <;>
    try solve | split <;> exact rejectEq
  by_cases h : NonceCipher.IsMsg p l ∧ l.length=r.length ∧ iv.length=p.nonceLen
  · obtain ⟨hl,he,hv⟩ := h
    have hr : NonceCipher.IsMsg p r := by change r.length∈p.msgLens;rw [←he];exact hl
    let i := BitString.equivFin p.nonceLen (PRF.wordFun p.nonceLen iv)
    have ei : nonce p.nonceLen i = iv := NonceDerivedCipher.nonce_index _ _ hv
    have mem : iv∈ws ↔ i∈us := by
      rw [←ei,List.mem_map]
      exact ⟨fun ⟨j,hj,e⟩ => (NonceDerivedCipher.nonce_inj _ e) ▸ hj,fun hi => ⟨_,hi,rfl⟩⟩
    change iv∈us.map (nonce p.nonceLen) ↔ i∈us at mem
    by_cases room : us.length<T <;> by_cases fresh : i∈us <;>
      dsimp only [i] at fresh mem <;>
      simp only [hl,hr,he,hv,room,mem,fresh,and_self,true_and,false_and,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false,Option.pure_def] <;> try exact rejectEq
    simpa only [PMF.map_comp,Function.comp_def,liftState,List.map_cons,NonceDerivedCipher.nonce_index _ _ hv,ws] using (legal l r iv hl he hv ws).symm
  · have h' : ¬(NonceCipher.IsMsg p l ∧ NonceCipher.IsMsg p r ∧ l.length=r.length ∧ iv.length=p.nonceLen) :=
      fun z => h ⟨z.1,z.2.2⟩
    have no : ¬(us.length<T ∧ NonceCipher.IsMsg p l ∧ l.length=r.length ∧ iv.length=p.nonceLen ∧
        iv∉us.map (nonce p.nonceLen)) := fun z => h ⟨z.2.1,z.2.2.1,z.2.2.2.1⟩
    simp only [h',no,ite_false]
    split <;> exact rejectEq

end Foundations.NonceChallengeExperiment

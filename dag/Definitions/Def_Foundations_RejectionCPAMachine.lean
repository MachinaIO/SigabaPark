import Definitions.Def_Foundations_RejectionCPA

/-! Adaptive CPA reduction for the rejection hybrid of Theorem 9.1. Both
challenge bits run the very same one-channel machine. The history and the
compiled routines are bounded using the simulated machine's clock and the
encryption algorithm's clock. -/

namespace Foundations.RejectionCPA
open SigabaNeo Cslib RejectionAdmission RejectionRouter AuthenticatedRejection

def logCap (T L : ℕ) := T*(2*L+1) + T

noncomputable def joint {σ : Type} (p : Cipher.Params) (one : Bool) (T : ℕ)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (History × σ) PMF (List Bool) := fun q (cs,s) =>
  if q.1 = 0 then
    if allow one T p cs q.2 then (O (0,q.2) s).map fun r => (r.1,r.1 :: cs,r.2)
    else PMF.pure ([],cs,s)
  else PMF.pure (rejectWord cs q.2,cs,s)

theorem before_cap {σ : Type} (p : Cipher.Params) (one : Bool) (T : ℕ)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (q : Fin 2 × List Bool)
    (s : History × σ) (hs : s.1.length < T) :
    route one (cpaRequest p) O q s = joint p one T O q s := by
  rcases s with ⟨cs,t⟩
  change cs.length < T at hs
  simp only [route,joint,allow,valid_eq,cpaRequest]
  by_cases he : q.1 = 0
  · simp only [he,ite_true]
    cases h : CPACipher.lorPair p false q.2 <;> cases one <;> cases cs <;>
      simp_all [slots,Nat.lt_min]
  · simp [he]

theorem joint_exact {σ : Type} (p : Cipher.Params) (one : Bool)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (A : Machine 2) (x : List Bool) (s : σ) :
    A.runWith (joint p one A.time O) x ([],s) =
      A.runWith (route one (cpaRequest p) O) x ([],s) := by
  symm
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  apply PKE.runWith_congr_budget (route one (cpaRequest p) O) _ (fun y => y.1.length) A.time
    (before_cap p one _ O) _ (hb.of_le (fun _ => le_rfl)) ([],s) (by simp)
  intro q t y hy
  rcases RejectionBudget.growth one _ O q t y hy with e | e <;> simp [e]

def invariant (T L : ℕ) (cs : History) := cs.length ≤ T ∧ ∀ c ∈ cs, c.length ≤ L

theorem storage (T L : ℕ) (cs : History) (hs : invariant T L cs) : (encodeTuple cs).length ≤ logCap T L := by
  have h := PKE.HybridRelay.log_length_le cs L hs.2
  exact h.trans ((Nat.mul_le_mul_right _ hs.1).trans (Nat.le_add_right ..))

theorem keeps {σ : Type} (p : Cipher.Params) (one : Bool) (T L : ℕ) (hL : 1 ≤ L)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (hc : ∀ w u, ∀ r ∈ (O (0,w) u).support, r.1.length ≤ L)
    (q : Fin 2 × List Bool) (cs : History) (u : σ) (hs : invariant T L cs)
    (r : List Bool × History × σ) (hr : r ∈ (joint p one T O q (cs,u)).support) :
    invariant T L r.2.1 ∧ r.1.length ≤ L := by
  simp only [joint] at hr
  split at hr
  · split at hr
    · rename_i ha
      have hn : cs.length < T := by
        have := (Bool.and_eq_true_iff.mp ha).1
        simp only [decide_eq_true_eq] at this
        exact this.trans_le (by cases one <;> simp [slots])
      rw [PMF.support_map] at hr
      obtain ⟨z,hz,rfl⟩ := hr
      have h := hc q.2 u z hz
      exact ⟨⟨by simp [hn], by simpa using And.intro h hs.2⟩,h⟩
    · obtain rfl : r = ([],cs,u) := by simpa using hr
      exact ⟨hs,by simp⟩
  · obtain rfl : r = (rejectWord cs q.2,cs,u) := by simpa using hr
    exact ⟨hs,by unfold rejectWord; split <;> simp_all⟩

noncomputable def handlers (p : Cipher.Params) (one : Bool) (T L : ℕ) :
    Fin 2 → Relay.FwdRoutine (3+3) 1 := fun o =>
  if o = 0 then encHandler p one T L (logCap T L) else RejectionTape.routine (L+1) T (logCap T L)

noncomputable def limit (p : Cipher.Params) (one : Bool) (T L : ℕ) :=
  max (encClock p one T L (logCap T L)) (RejectionTape.clock (L+1) T (logCap T L))

noncomputable def machine (p : Cipher.Params) (one : Bool) (Tₑ : ℕ) (A : Machine 2) : Machine 1 :=
  InlineFwd.fwdMachine (handlers p one A.time (Tₑ+1)) A [] (limit p one A.time (Tₑ+1)) (Tₑ+1)

theorem run {σ : Type} (p : Cipher.Params) (one : Bool) (Tₑ : ℕ) (A : Machine 2)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (hc : ∀ w u, ∀ r ∈ (O (0,w) u).support, r.1.length ≤ Tₑ+1)
    (hd : ∀ u, O (0,[]) u = PMF.pure ([],u)) (x : List Bool) (u : σ) :
    (machine p one Tₑ A).runWith O x u =
      (A.runWith (route one (cpaRequest p) O) x ([],u)).map (fun r => (r.1,r.2.2)) := by
  let T := A.time
  let L := Tₑ+1
  let B := logCap T L
  rw [← joint_exact]
  apply InlineFwd.runWith_fwdMachine (handlers p one T L) A [] (limit p one T L) L O encodeTuple
    (invariant T L) (joint p one T O)
  · intro o; by_cases he : o = 0
    · rw [handlers,if_pos he]; exact Nat.le_max_left (encClock p one T L B) (RejectionTape.clock (L+1) T B)
    · rw [handlers,if_neg he]; exact Nat.le_max_right (encClock p one T L B) (RejectionTape.clock (L+1) T B)
  · intro o q cs hq hs
    have hlog := storage T L cs hs
    by_cases he : o = 0
    · rw [handlers,if_pos he]
      convert enc_law O p one T L B q cs hq hs.2 hlog hc hd using 1
      funext s
      cases ha : allow one T p cs q <;> simp [joint,he,ha,PMF.map_comp,Function.comp_def]
    · rw [handlers,if_neg he]
      have hb : q.length ≤ B := hq.trans (Nat.le_add_left ..)
      convert RejectionTape.realizes O (L+1) T B cs q hs.1
        (fun c h => Nat.lt_succ_of_le (hs.2 c h)) hb hlog using 1
      funext s
      simp [joint,he]
  · intro o q cs s _ hs r hr
    exact keeps p one T L (Nat.succ_pos _) O hc (o,q) cs s hs r hr
  · exact ⟨by simp,by simp⟩
  · rfl

noncomputable def costFactor (p : Cipher.Params) (one : Bool) (T Tₑ : ℕ) :=
  InlineFwd.fwdFactor0 (handlers p one T (Tₑ+1)) (limit p one T (Tₑ+1)) (Tₑ+1) 0 *
    InlineFwd.wsFactor 0

theorem cost_le (p : Cipher.Params) (one : Bool) (Tₑ : ℕ) (A : Machine 2) :
    (machine p one Tₑ A).cost ≤ costFactor p one A.time Tₑ * A.cost :=
  InlineFwd.cost_fwdMachine_le _ _ _ _ _

private theorem empty_request (p : Cipher.Params) (b : Bool) : CPACipher.lorPair p b [] = none := by
  have h : decodeArgs 2 [] = none := by
    cases hh : decodeArgs 2 [] with
    | none => rfl
    | some xs =>
      have he := EtM.decodeArgs_some hh
      cases xs with
      | nil => simp at he
      | cons x xs => simp [Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at he
  simp [CPACipher.lorPair,h]

theorem probability (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2) :
    outputsOne (CPACipher.cpaExp p (AE.enc p impl) b
      (machine p one (impl.machine AE.Alg.enc).time A)) =
      outputsOne (game p impl one b true A) := by
  let Te := (impl.machine AE.Alg.enc).time
  have key (k : List Bool) :
      (machine p one Te A).runWith (CPACipher.cpaOracle p (AE.enc p impl k) b) (Cipher.paramsWord p) () =
      (A.runWith (oracle p impl one b true k) (Cipher.paramsWord p) ([],false)).map
        (fun y => (y.1,())) := by
    let O := CPACipher.cpaOracle p (AE.enc p impl k) b
    have hc : ∀ w u, ∀ r ∈ (O (0,w) u).support, r.1.length ≤ Te+1 := by
      intro w u r hr
      simp only [O,CPACipher.cpaOracle] at hr
      split at hr
      · rw [PMF.support_map] at hr
        obtain ⟨c,hc,rfl⟩ := hr
        exact (ElGamalR.length_out1_le impl AE.Alg.enc _ _ c hc).trans (Nat.le_succ _)
      · obtain rfl : r = ([],u) := by simpa using hr
        simp
    rw [run p one Te A O hc (by simp [O,CPACipher.cpaOracle,empty_request]),cpa_run]
    have he := CSKit.runWith_forget _ _ (forget_flag p impl one b k)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) [] false
    change (A.runWith (oracle p impl one b true k) _ _).map _ =
      A.runWith (localOracle p impl one b k) _ _ at he
    rw [← he,PMF.map_comp,PMF.map_comp]
    rfl
  have hg : CPACipher.cpaExp p (AE.enc p impl) b (machine p one Te A) =
      (game p impl one b true A).map (fun y => (y.1,())) := by
    rw [CPACipher.cpaExp,game,PMF.map_bind]
    exact congrArg _ (funext key)
  rw [hg,outputsOne,prob,PMF.toOuterMeasure_map_apply]
  rfl

end Foundations.RejectionCPA

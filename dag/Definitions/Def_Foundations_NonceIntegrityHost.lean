import Definitions.Def_Foundations_NonceIntegrityAdaptive

namespace Foundations.NonceIntegrityHost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing NonceSealTape

theorem same {σ : Type} (p : AEAD.Params) (T : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (s : List W × σ) (room : s.1.length<T) :
    NonceSealReduction.router p E I ke O q s = NonceIntegrityTransition.joint p T E I ke O q s := by
  unfold NonceSealReduction.router NonceIntegrityTransition.joint NonceIntegrityPlan.choice
  cases eq : decodeArgs 3 q.2 with
  | none => rfl
  | some xs =>
    rcases xs with _ | ⟨m, _ | ⟨d, _ | ⟨iv, _ | ⟨v,vs⟩⟩⟩⟩ <;> try rfl
    simp only [room,true_and]
    split <;> rfl

theorem growth {σ : Type} (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (s : List W × σ)
    (z : W × List W × σ) (hz : z ∈ (NonceSealReduction.router p E I ke O q s).support) :
    z.2.1.length ≤ s.1.length+1 := by
  unfold NonceSealReduction.router at hz
  split at hz
  · split at hz
    · obtain ⟨c,_,hh⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
      simp
    · obtain rfl : z=([],s) := by simpa using hz
      simp
  · obtain rfl : z=([],s) := by simpa using hz
    simp

theorem run {σ : Type} (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (empty : ∀ u, O (0,[]) u = PMF.pure ([],u)) (x : W) (u : σ) :
    (NonceIntegrityAdaptive.machine p R E I ke A).runWith O x u =
      (A.runWith (NonceSealReduction.router p E I ke O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  rw [NonceIntegrityAdaptive.run _ _ _ _ _ _ O hR empty]
  apply congrArg
  symm
  have hb := (MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  exact PKE.runWith_congr_budget _ _ (fun s : List W × σ => s.1.length) A.time
    (same p A.time E I ke O) (growth p E I ke O) (hb.of_le (fun _ => le_rfl)) ([],u) (by simp)

theorem sign_length (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km w : W)
    (u : List NonceMAC.Triple) (z : W × List NonceMAC.Triple) (hz : z ∈ (NonceMAC.signOracle M J km (0,w) u).support) :
    z.1.length ≤ (J.machine NonceMAC.Alg.sign).time := by
  unfold NonceMAC.signOracle at hz
  split at hz
  · split at hz
    · obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ElGamalR.length_out1_le J NonceMAC.Alg.sign _ _ t ht
    · obtain rfl : z=([],u) := by simpa using hz
      exact Nat.zero_le _
  · obtain rfl : z=([],u) := by simpa using hz
    exact Nat.zero_le _

theorem sign_empty (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : W)
    (u : List NonceMAC.Triple) : NonceMAC.signOracle M J km (0,[]) u = PMF.pure ([],u) := by
  have e : decodeArgs 2 [] = none := by
    cases h : decodeArgs 2 [] with
    | none => rfl
    | some xs =>
      have hh := EtM.decodeArgs_some h
      cases xs with
      | nil => simp at hh
      | cons x xs => simp [encodeTuple_cons,MultiTapeTM.frame] at hh
  simp [NonceMAC.signOracle,e]

end Foundations.NonceIntegrityHost

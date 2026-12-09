import Definitions.Def_Foundations_NonceRouteAdaptive

namespace Foundations.NonceRouteHost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing NonceSealTape NonceRouteTransition

theorem oracleLength (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (b : Bool) (ke w : W)
    (u : List W) (z : W × List W) (hz : z ∈ (NonceCipher.ncpaOracle E I b ke (0,w) u).support) :
    z.1.length ≤ (I.machine NonceCipher.Alg.enc).time := by
  unfold NonceCipher.ncpaOracle at hz
  split at hz
  · split at hz
    · obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ElGamalR.length_out1_le I NonceCipher.Alg.enc _ _ c hc
    · obtain rfl : z=([],u) := by simpa using hz
      exact Nat.zero_le _
  · obtain rfl : z=([],u) := by simpa using hz
    exact Nat.zero_le _

theorem empty (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (b : Bool) (ke : W)
    (u : List W) : NonceCipher.ncpaOracle E I b ke (0,[]) u = PMF.pure ([],u) := by
  have e : decodeArgs 3 [] = none := by
    cases h : decodeArgs 3 [] with
    | none => rfl
    | some xs =>
      have hh := EtM.decodeArgs_some h
      cases xs with
      | nil => simp at hh
      | cons x xs => simp [encodeTuple_cons,MultiTapeTM.frame] at hh
  simp [NonceCipher.ncpaOracle,e]

noncomputable def capped (p : AEAD.Params) (T : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : W)
    (O : Fin 1 × W → StateT (List W) PMF W) (q : Fin 1 × W) (s : List W) :=
  if s.length<T then AssociatedEtMPrivacy.router p M J km O q s else PMF.pure ([],s)

theorem diagonal (p : AEAD.Params) (T : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : W)
    (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (b : Bool) (ke : W)
    (hm : E.msgLens=p.msgLens) (hn : E.nonceLen=p.nonceLen) (q : Fin 1 × W) (s : List W) :
    let O := NonceCipher.ncpaOracle E I b ke
    joint p T M J km O q (s,s) = (capped p T M J km O q s).map (fun z => (z.1,z.2,z.2)) := by
  dsimp only
  unfold joint choice capped AssociatedEtMPrivacy.router
  cases eq : decodeArgs 4 q.2 with
  | none => by_cases room : s.length<T <;> simp [room]
  | some xs =>
    rcases xs with _ | ⟨l, _ | ⟨r, _ | ⟨d, _ | ⟨iv, _ | ⟨v,vs⟩⟩⟩⟩⟩ <;>
      try solve | by_cases room : s.length<T <;> simp [room]
    by_cases ha : AEAD.IsMsg p l ∧ AEAD.IsMsg p r ∧ l.length=r.length ∧ AEAD.IsAD p d ∧ iv.length=p.nonceLen ∧ iv ∉ s
    · have h₁ : NonceCipher.IsMsg E l := by simpa [NonceCipher.IsMsg,AEAD.IsMsg,hm] using ha.1
      have h₂ : NonceCipher.IsMsg E r := by simpa [NonceCipher.IsMsg,AEAD.IsMsg,hm] using ha.2.1
      have h₃ : decodeArgs 3 (encodeTuple [l,r,iv]) = some [l,r,iv] := CPACipher.decodeArgs_encodeTuple [l,r,iv]
      by_cases room : s.length<T <;> simp [room,ha,NonceCipher.ncpaOracle,h₃,h₁,h₂,ha.2.2.1,hn,ha.2.2.2.2.1,ha.2.2.2.2.2,
        PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    · by_cases room : s.length<T <;> simp [room,ha]

theorem growth (p : AEAD.Params) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : W)
    (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (b : Bool) (ke : W)
    (q : Fin 1 × W) (s : List W) (z : W × List W)
    (hz : z ∈ (AssociatedEtMPrivacy.router p M J km (NonceCipher.ncpaOracle E I b ke) q s).support) :
    z.2.length ≤ s.length+1 := by
  unfold AssociatedEtMPrivacy.router at hz
  split at hz
  · split at hz
    · obtain ⟨y,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      unfold NonceCipher.ncpaOracle at hy
      split at hy
      · split at hy
        · obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy; simp
        · obtain rfl : y=([],s) := by simpa using hy
          simp
      · obtain rfl : y=([],s) := by simpa using hy
        simp
    · obtain rfl : z=([],s) := by simpa using hz
      simp
  · obtain rfl : z=([],s) := by simpa using hz
    simp

theorem cap_exact (p : AEAD.Params) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (km : W)
    (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (b : Bool) (ke : W) (A : Machine 1) (x : W) :
    let O := NonceCipher.ncpaOracle E I b ke
    A.runWith (AssociatedEtMPrivacy.router p M J km O) x [] = A.runWith (capped p A.time M J km O) x [] := by
  dsimp only
  have hb := (MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  apply PKE.runWith_congr_budget _ _ List.length A.time (by intro q s h; simp [capped,h]) _
    (hb.of_le (fun _ => le_rfl)) [] (by simp)
  exact growth p M J km E I b ke

end Foundations.NonceRouteHost

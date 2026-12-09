import Definitions.Def_Foundations_ThresholdFixedHosts
import Definitions.Def_Foundations_RejectionBudget

/-! # Bounding the simulator's private challenge history by the adversary clock -/
namespace Foundations.GenericThresholdDecC.Adaptive
open SigabaNeo Cslib
open GenericThresholdSig (Word)

theorem encrypt_log {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) (O : Host τ)
    (log : Hybrid.ChallengeLog) (u : τ) (r : Word × Hybrid.ChallengeLog × τ)
    (hr : r ∈ (encrypt p b S E k j L pk m d O log u).support) :
    ∃ c,r.2.1=log++[(c,d)] := by
  simp only [encrypt,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
  obtain ⟨_,_,z,_,rfl⟩ := hr
  exact ⟨_,rfl⟩

theorem growth {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk ids : Word) (sk : Fin p.n → Word) (outer : Bool)
    (O : Host τ) (q : Fin 3 × Word) (s : Private × τ) (r : Word × Private × τ)
    (hr : r ∈ (handler p b S E k j pk ids sk outer O q s).support) :
    r.2.1.2=s.1.2 ∨ ∃ c d,r.2.1.2=s.1.2++[(c,d)] := by
  unfold handler route at hr
  dsimp only at hr
  split at hr
  · split at hr
    · split at hr
      · split at hr <;> simp only [PMF.support_pure,Set.mem_singleton_iff] at hr <;> subst r <;> exact Or.inl rfl
      · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
        subst r;exact Or.inl rfl
    · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r;exact Or.inl rfl
  · split at hr
    · split at hr
      · split at hr
        · split at hr
          · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
            obtain ⟨c,hc⟩ := encrypt_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy
            exact Or.inr ⟨c,_,hc⟩
          · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
            subst r;exact Or.inl rfl
        · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
          subst r;exact Or.inl rfl
      · split at hr
        · split at hr
          · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
            exact Or.inl rfl
          · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
            subst r;exact Or.inl rfl
        · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
          subst r;exact Or.inl rfl
    · simp only [PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r;exact Or.inl rfl

noncomputable def capped {τ : Type} (T : ℕ) (H : Fin 3 × Word → StateT (Private × τ) PMF Word) :
    Fin 3 × Word → StateT (Private × τ) PMF Word := fun q s =>
  if s.1.2.length<T then H q s else PMF.pure ([],s)

theorem cap_exact {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (pk ids : Word) (sk : Fin p.n → Word) (outer : Bool)
    (O : Host τ) (A : Machine 3) (x : Word) (u : τ) :
    let H := handler p b S E k j pk ids sk outer O
    A.runWith (capped A.time H) x ((.fresh,[]),u)=A.runWith H x ((.fresh,[]),u) := by
  intro H
  symm
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).1
  apply PKE.runWith_congr_budget H _ (fun s => s.1.2.length) A.time _ _
    (hb.of_le (fun _ => le_rfl)) ((.fresh,[]),u) (by simp)
  · intro q s h;simp [capped,h]
  · intro q s y hy
    rcases growth p b S E k j pk ids sk outer O q s y hy with h|⟨c,d,h⟩ <;> simp [h]

end Foundations.GenericThresholdDecC.Adaptive

import Definitions.Def_Foundations_SigChallengeIDPrimitiveWitness

/-! # Signing history of the full adaptive identification experiment

The signing log records precisely enabled responses on valid challenge
lengths and live prover indices. It may contain repeated queries. The log
and the first successful verifier completion share one machine execution.
-/
namespace Foundations.SigChallengeIDSigningHistory
open SigabaNeo Cslib MACChallengeIDTrace SigChallengeIDExtraction SigChallengeIDExtractedGame
open SigChallengeIDFreshWitness SigChallengeIDPrimitiveWitness SigChallengeIDActiveCalls

abbrev Journal := State × List Pair

noncomputable def signing (atk : ID.Attack) (n : ℕ) (op : Fin 6) (req : W) (s : ID.GameState) : Bool :=
  if op=2 ∧ atk.probeProver ∧ !s.impersonating then
    match decodeArgs 2 req with
    | some [idx,c] => (ID.decodeIndex idx).any (fun i => (s.provers.getD i none).isSome && c.length=n)
    | _ => false
  else false

noncomputable def handler (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (atk : ID.Attack) (vk sk : W)
    (q : Fin atk.channels.length × W) (s : Journal) : PMF (W × Journal) :=
  (SigChallengeIDExtraction.oracle p I atk vk sk q s.1).map fun x =>
    (x.1,x.2, if signing atk n (atk.channels.get q.1) q.2 s.1.1.game then
      s.2++[(second q.2,x.1)] else s.2)

theorem proj (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (atk : ID.Attack) (vk sk input : W)
    (A : Machine atk.channels.length) :
    A.runWith (SigChallengeIDExtraction.oracle p I atk vk sk) input (({} : Trace),none) =
      (A.runWith (handler p I n atk vk sk) input ((({} : Trace),none),[])).map (fun x => (x.1,x.2.1)) := by
  apply Relay.runWith_stateMap (handler p I n atk vk sk) _ Prod.fst _ _ ((({} : Trace),none),[])
  intro q s
  simp [handler,PMF.map_comp,Function.comp_def]
  exact (PMF.map_id _).symm

theorem consistent (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (atk : ID.Attack) (vk sk input : W)
    (A : Machine atk.channels.length) :
    ∀ x ∈ (A.runWith (handler p I n atk vk sk) input ((({} : Trace),none),[])).support,
      ∀ r ∈ x.2.2,r.1 ∈ x.2.1.1.past := by
  let inv (s : Journal) := ∀ r ∈ s.2,r.1 ∈ s.1.1.past
  apply Split.support_runWith_inv _ inv _ _ _ (by simp [inv])
  intro q s hs x hx
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  let op := atk.channels.get q.1
  intro pair hp
  by_cases flag : signing atk n op q.2 s.1.1.game=true
  · have cond : op=2 ∧ ¬s.1.1.game.impersonating=true := by
      unfold signing at flag; split at flag
      · rename_i h; exact ⟨h.1,by simpa using h.2.2⟩
      · contradiction
    change pair ∈ (if signing atk n op q.2 s.1.1.game then _ else _) at hp
    rw [if_pos flag] at hp
    change pair.1 ∈ (record atk op q.2 r.1 s.1.1 r.2).past
    rw [show (record atk op q.2 r.1 s.1.1 r.2).past=insert (second q.2) s.1.1.past from if_pos cond]
    rcases List.mem_append.mp hp with h|h
    · exact Finset.mem_insert_of_mem (hs _ h)
    · have eq := List.mem_singleton.mp h
      simp [eq]
  · change pair ∈ (if signing atk n op q.2 s.1.1.game then _ else _) at hp
    rw [if_neg flag] at hp
    change pair.1 ∈ (if _ then insert _ s.1.1.past else s.1.1.past)
    split
    · exact Finset.mem_insert_of_mem (hs _ hp)
    · exact hs _ hp

noncomputable def terminal (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (atk : ID.Attack)
    (A : Machine atk.channels.length) (test : W → Journal → Prop) : ENNReal :=
  ∑' k, (ID.gen p I) k * (A.runWith (handler p I n atk k.1 k.2)
    (encodeTuple [ID.paramsWord p,if atk.givesVk then k.1 else []]) ((({} : Trace),none),[])).toOuterMeasure
      {x | test k.1 x.2}

theorem lift_bound (p : ID.Params) (I : Impl ID.sig) (n : ℕ) (atk : ID.Attack)
    (A : Machine atk.channels.length) (test : W → Journal → Prop)
    (link : ∀ k ∈ (ID.gen p I).support, ∀ s : Journal, Valid p I n k.1 s.1 →
      (∀ r ∈ s.2, r.1 ∈ s.1.1.past) → test k.1 s) :
    success p I n atk A ≤ terminal p I n atk A test := by
  apply tsum_le_tsum
  intro k
  by_cases hk : k ∈ (ID.gen p I).support
  · apply mul_le_mul' le_rfl
    rw [proj,PMF.toOuterMeasure_map_apply]
    apply PMF.toOuterMeasure_mono
    intro x hx
    exact link k hk x.2 hx.1 (consistent p I n atk k.1 k.2 _ A x hx.2)
  · have zero := (PMF.apply_eq_zero_iff ..).2 hk
    simp [zero]

theorem mac_reduction (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n∈q.msgLens)
    (A : Machine ID.Attack.weakActive.channels.length) :
    let I := mac p q J n
    (ID.exp p I ID.Attack.weakActive A).toOuterMeasure {x | x.2.won=true} ≤
      terminal p I n ID.Attack.weakActive A (fun k s => ∃ c z, s.1.2=some (c,z) ∧
        MAC.forgeryWins q J k s.2 (encodeTuple [c,z])=PMF.pure true) +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  intro I
  refine (extraction p I n (fun v t => fresh _ _ _ _ _ _ _ _ v t) _ A).trans (add_le_add ?_ le_rfl)
  apply lift_bound
  intro k hk s valid log
  change k ∈ (ID.gen p (mac p q J n)).support at hk
  rw [SigChallengeIDKeyedGames.mac_keys,PMF.mem_support_map_iff] at hk
  obtain ⟨w,hw,rfl⟩ := hk
  exact mac_wins p q J n hn w (BitString.length_of_mem_support_uniformList hw) s.1 valid s.2 log

theorem sig_reduction (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n∈q.msgLens) (A : Machine ID.Attack.active.channels.length) :
    let I := signature p q J n
    (ID.exp p I ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      terminal p I n ID.Attack.active A (fun vk s => ∃ c z, s.1.2=some (c,z) ∧
        Signature.verify q J vk c z=PMF.pure [true] ∧ Signature.Wins q (some (c,z),s.2,[true])) +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  intro I
  refine (extraction p I n (fun v t => fresh _ _ _ _ _ _ _ _ v t) _ A).trans (add_le_add ?_ le_rfl)
  apply lift_bound
  intro k hk s valid log
  change k ∈ (ID.gen p (signature p q J n)).support at hk
  rw [SigChallengeIDKeyedGames.sig_keys] at hk
  exact sig_wins p q J n hn k.1 (SigChallengeID.sig_sizes q J k hk).1 s.1 valid s.2 log

end Foundations.SigChallengeIDSigningHistory

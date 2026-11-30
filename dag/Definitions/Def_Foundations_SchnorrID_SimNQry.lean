import Definitions.Def_Foundations_SchnorrID_SimNPre

/-!
# Schnorr identification: the simulated queries of the impersonator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
The queries of `A` in the closed simulator `SimN.simN`, from the invariants `EmbPreO`/`EmbPost`
of `Def_Foundations_SchnorrID_SimNPre`:

* `pre_query`: a query before the attempt that is not the attempt (answered `[]`; channel `2`
  erases the buffer; channel `0` sets the flag);
* `pre_attempt`: the attempt leads to the stopping state; then the coins and the installation of
  the attempt answer give `EmbPost c`;
* `post_query`: a query after the attempt other than a well-formed verifier finish (channel `2`
  parses the buffer and rejects);
* `post_finish`: a verifier finish `false :: frame z`: the machine halts with
  `encodeTuple [c, z]`.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {full : Bool} {x y : List Bool}

theorem detPath_weaken {k : ℕ} {S : Type} (N : MultiTapePTM k Bool S) (stop : S → Bool) :
    ∀ (n : ℕ) (c c' : Config k Bool S Empty y), DetPath N stop n c c' →
      DetPath N (fun _ => false) n c c' := by
  intro n
  induction n with
  | zero => intro c c' h; exact h
  | succ n ih =>
    intro c c' ⟨⟨q, hq, _⟩, hd, hp⟩
    exact ⟨⟨q, hq, rfl⟩, hd, ih _ _ hp⟩

theorem emb_receive (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (o : Fin 3)
    (nx : Fin A.states) (r : List Bool) (ho : o ≠ 2) (q : Option (NS A ℓ Tc))
    (ipN : Fin (y.length + 2)) (L : List Bool) (Fc : ℤ → Option Bool) (pc : ℤ)
    (Fa : ℤ → Option Bool) (pa : ℤ) :
    emb (cA.receive o nx r) q ipN L Fc pc Fa pa = emb cA q ipN L Fc pc Fa pa := by
  unfold emb; rw [embF_receive _ _ _ _ ho, embP_receive _ _ _ _ ho]

/-- **A query before the attempt that is not the attempt.** -/
theorem pre_query (ob : Option Bool) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (imp : Bool) (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ)
    (h : EmbPreO A ℓ Tc full x y ob cA (f + 1) imp cN t) (q : Fin A.states)
    (hq : cA.tapes.state = some q) (b' : Bool) (o : Fin 3) (w : List Bool)
    (g : List Bool → Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (hs : stepO A.machine cA q (ob.getD b') = .inr ((o, w), g)) (h1 : o = 1 → imp = false) :
    ∃ n c'', n + 1 ≤ t ∧ DetPath (simN A ℓ Tc full) stopN n (stepB (simN A ℓ Tc full) b' cN) c'' ∧
      EmbPreO A ℓ Tc full x y none (g []) f (imp || decide (o = 0)) c'' (t - 1 - n) := by
  obtain ⟨q0, sd, ipN, hq0, hmir, hip, hans, rfl, hpot⟩ := h
  rw [hq] at hq0; cases hq0
  obtain ⟨nx, htr, rfl, rfl⟩ := stepO_inr cA q _ o w g hs
  rw [sim_query full cA q _ sd (false, imp) ob ipN _ _ _ _ hmir hans b' o nx htr]
  have hip' : (cA.receive o nx []).tapes.inputPos = cA.tapes.inputPos := rfl
  have hans' := ansOK_receive cA false _ 0 hans o nx
  simp only [Bool.false_and] at hans'
  unfold potPre at hpot
  rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
  · refine ⟨0, _, by omega, rfl, nx, sd, ipN, rfl, hip' ▸ hmir, by rw [hip']; omega, hans', ?_, ?_⟩
    · rw [emb_receive _ _ _ _ (by decide)]; simp [qNext]
    · rw [buf_receive _ _ _ _ (by decide)]; unfold potPre; omega
  · have himp := h1 rfl; subst himp
    refine ⟨0, _, by omega, rfl, nx, sd, ipN, rfl, hip' ▸ hmir, by rw [hip']; omega, hans', ?_, ?_⟩
    · rw [emb_receive _ _ _ _ (by decide)]; simp [qNext]
    · rw [buf_receive _ _ _ _ (by decide)]; unfold potPre; omega
  · have hq2 : qNext (ℓ := ℓ) (Tc := Tc) 2 nx sd (false, imp) = sPh 0 none (nx, sd, (false, imp)) :=
      rfl
    rw [hq2]
    have he := erase_runs (simN A ℓ Tc full) stopN (tBuf A.tapes) (sPh 0 none (nx, sd, (false, imp)))
      (sPh 1 none (nx, sd, (false, imp))) (sSim nx sd (false, imp) none) rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) ipN
      (embF cA (mirL y Tc full) (fun _ => none) (fun _ => none)) (embP cA 0 0) []
      (cA.channels 2).queryBuffer (embF_buf _ _ _ _) (embP_buf _ _ _)
    refine ⟨_, _, by omega, he, nx, sd, ipN, rfl, hip' ▸ hmir, by rw [hip']; omega, hans', ?_, ?_⟩
    · simp only [emb, embF_receive2, embP_receive2]
      have : (imp || decide ((2 : Fin 3) = 0)) = imp := by simp
      rw [this]
    · rw [buf_receive2]; unfold potPre; simp only [List.length_nil]; omega

/-- **The attempt**: the stopping state, then for every challenge the coins and the installation
of the attempt answer. -/
theorem pre_attempt (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ)
    (h : EmbPreO A ℓ Tc full x y none cA (f + 1) true cN t) (q : Fin A.states)
    (hq : cA.tapes.state = some q) (b : Bool) (w : List Bool)
    (g : List Bool → Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (hs : stepO A.machine cA q b = .inr ((1, w), g)) :
    1 ≤ t ∧ (∃ q', (stepB (simN A ℓ Tc full) b cN).tapes.state = some q' ∧ stopN q' = true) ∧
      ∀ c : Chal ℓ, ∃ (m : ℕ) (c'' : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t'' : ℕ),
        t - 1 = ℓ + (t'' + m) ∧
        DetPath (simN A ℓ Tc full) (fun _ => false) m
          ((simN A ℓ Tc full).runClosedConfigFromCoins (List.ofFn c)
            (stepB (simN A ℓ Tc full) b cN)) c'' ∧
        EmbPost A ℓ Tc full x y c (g (encodeTuple [unary 0, List.ofFn c])) f c'' t'' := by
  obtain ⟨q0, sd, ipN, hq0, hmir, hip, hans, rfl, hpot⟩ := h
  rw [hq] at hq0; cases hq0
  obtain ⟨nx, htr, rfl, rfl⟩ := stepO_inr cA q _ 1 w g hs
  rw [sim_query full cA q _ sd (false, true) none ipN _ _ _ _ hmir hans b 1 nx htr]
  have hq1 : qNext (ℓ := ℓ) (Tc := Tc) 1 nx sd (false, true) = sDraw nx sd 0 := rfl
  rw [hq1]
  unfold potPre at hpot
  refine ⟨by omega, ⟨_, rfl, rfl⟩, fun c => ?_⟩
  have hi := install_runs (ℓ := ℓ) (Tc := Tc) full nx sd ipN
    (embF cA (mirL y Tc full) (fun _ => none) (fun _ => none)) (embP cA 0 0) []
    (embF_chl _ _ _ _) (embP_chl _ _ _) (embF_ans _ _ _ _) (embP_ans _ _ _) c
  rw [embF_upd, embP_upd] at hi
  refine ⟨5 * ℓ + 7, _, t - 1 - ℓ - (5 * ℓ + 7), by omega, hi, nx, sd, ipN, true,
    tapeOfList (ansW (List.ofFn c)), 0, rfl, hmir, by simp only [inputPos_receive]; omega,
    ?_, ?_, ?_⟩
  · obtain ⟨h0, h2, -⟩ := hans
    refine ⟨by simp [Config.receive, h0], by simp [Config.receive, h2], ?_⟩
    simp [Config.receive, ansW_eq]
  · rw [emb_receive _ _ _ _ (by decide)]; rfl
  · rw [buf_receive _ _ _ _ (by decide)]; unfold potPost; omega

/-- **A query after the attempt** other than a well-formed verifier finish. -/
theorem post_query (c : Chal ℓ) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ)
    (h : EmbPost A ℓ Tc full x y c cA (f + 1) cN t) (q : Fin A.states)
    (hq : cA.tapes.state = some q) (b : Bool) (o : Fin 3) (w : List Bool)
    (g : List Bool → Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (hs : stepO A.machine cA q b = .inr ((o, w), g)) (h2 : o = 2 → finZ w = none) :
    ∃ n c'', n + 1 ≤ t ∧
      DetPath (simN A ℓ Tc full) (fun _ => false) n (stepB (simN A ℓ Tc full) b cN) c'' ∧
      EmbPost A ℓ Tc full x y c (g []) f c'' (t - 1 - n) := by
  obtain ⟨q0, sd, ipN, live, Fa, pa, hq0, hmir, hip, hans, rfl, hpot⟩ := h
  rw [hq] at hq0; cases hq0
  obtain ⟨nx, htr, rfl, rfl⟩ := stepO_inr cA q _ o w g hs
  rw [sim_query full cA q _ sd (true, live) none ipN _ _ _ _ hmir hans b o nx htr]
  have hip' : (cA.receive o nx []).tapes.inputPos = cA.tapes.inputPos := rfl
  have hans' := ansOK_receive cA live Fa pa hans o nx
  unfold potPost at hpot
  rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
  · refine ⟨0, _, by omega, rfl, nx, sd, ipN, live, Fa, pa, rfl, hip' ▸ hmir,
      by rw [hip']; omega, by simpa using hans', ?_, ?_⟩
    · rw [emb_receive _ _ _ _ (by decide)]; rfl
    · rw [buf_receive _ _ _ _ (by decide)]; unfold potPost; omega
  · refine ⟨0, _, by omega, rfl, nx, sd, ipN, false, Fa, pa, rfl, hip' ▸ hmir,
      by rw [hip']; omega, by simpa using hans', ?_, ?_⟩
    · rw [emb_receive _ _ _ _ (by decide)]; rfl
    · rw [buf_receive _ _ _ _ (by decide)]; unfold potPost; omega
  · have hq2 : qNext (ℓ := ℓ) (Tc := Tc) 2 nx sd (true, live) = sPh 8 none (nx, sd, (true, live)) :=
      rfl
    rw [hq2]
    obtain ⟨n, hn, hd⟩ := parse_rej A ℓ Tc full (nx, sd, (true, live)) ipN
      (embF cA (mirL y Tc full) (tapeOfList (List.ofFn c)) Fa) (embP cA ℓ pa) []
      (cA.channels 2).queryBuffer (h2 rfl) (embF_buf _ _ _ _) (embP_buf _ _ _)
    refine ⟨n, _, by omega, detPath_weaken _ _ _ _ _ hd, nx, sd, ipN, live, Fa, pa, rfl,
      hip' ▸ hmir, by rw [hip']; omega, by simpa using hans', ?_, ?_⟩
    · simp only [emb, embF_receive2, embP_receive2]
    · rw [buf_receive2]; unfold potPost; simp only [List.length_nil]; omega

/-- **The verifier finish** `false :: frame z`: the machine halts with `encodeTuple [c, z]`. -/
theorem post_finish (c : Chal ℓ) (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (f : ℕ)
    (cN : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y) (t : ℕ)
    (h : EmbPost A ℓ Tc full x y c cA (f + 1) cN t) (q : Fin A.states)
    (hq : cA.tapes.state = some q) (b : Bool) (w z : List Bool)
    (g : List Bool → Config A.tapes Bool (Fin A.states) (Fin 3) x)
    (hs : stepO A.machine cA q b = .inr ((2, w), g)) (hz : finZ w = some z) :
    ReachC (simN A ℓ Tc full) cN t b fun c' t' => c'.tapes.state = none ∧
      c'.tapes.output = encodeTuple [List.ofFn c, z] ∧ f ≤ t' := by
  obtain ⟨q0, sd, ipN, live, Fa, pa, hq0, hmir, hip, hans, rfl, hpot⟩ := h
  rw [hq] at hq0; cases hq0
  obtain ⟨nx, htr, rfl, -⟩ := stepO_inr cA q _ 2 w g hs
  have hw := (finZ_eq_some_iff _ z).1 hz
  unfold potPost at hpot
  obtain ⟨n, c', hn, hd, hh, ho⟩ := parse_acc A ℓ Tc full (nx, sd, (true, live)) ipN
    (embF cA (mirL y Tc full) (tapeOfList (List.ofFn c)) Fa) (embP cA ℓ pa) z (List.ofFn c)
    (by rw [embF_buf, hw]) (by rw [embP_buf, hw]) (embF_chl _ _ _ _)
    (by rw [embP_chl, List.length_ofFn])
  have hl : (List.ofFn c).length = ℓ := List.length_ofFn
  refine ⟨n, c', t - 1 - n, ?_, ?_, hh, ho, ?_⟩
  · rw [hw] at hpot; omega
  · rw [sim_query full cA q _ sd (true, live) none ipN _ _ _ _ hmir hans b 2 nx htr]
    exact detPath_weaken _ _ _ _ _ hd
  · rw [hw] at hpot; omega

end SimN
end SchnorrID
end Foundations

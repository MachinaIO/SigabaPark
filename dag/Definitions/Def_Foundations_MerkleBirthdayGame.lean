import Definitions.Def_Foundations_MerkleOnlineLeaves

/-! # Stateless Merkle forgery with its birthday loss

For an adaptive user receiving at most Q successful signatures, an independent
leaf draw on each request costs at most choose(Q,2)/q^d in addition to the
key-derivation distinguisher and the indexed-signature forgery loss. The
reductions run the same online leaf sampler as the real experiment. -/
namespace Foundations.MerkleBirthdayGame
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleIndexedForger MerkleSlotExperiment
open MerklePrefixGame MerkleSlotExtraction MerkleDerivationGame MerkleScheduledGame MerkleOnlineLeaves
variable {K S W C Coins : Type} [Fintype Coins] [Nonempty Coins] {q : ℕ} [NeZero q]
abbrev I (q : ℕ) := Fin q
abbrev Client (q : ℕ) (K W C : Type) := K → User (I q) K W C (Forgery (I q) K W C)

noncomputable def eventGame (gen : Coins → K × S) (serial : K → W) (sign : S → I q → W → C) (d : ℕ)
    (A : Attacker (I q) K W C) (tables : PMF (Addr d (I q) → Coins)) (P : (K × Forgery (I q) K W C) × Log (I q) W → Prop) :=
  (uniformOfFintype Coins).bind fun r => tables.bind fun t =>
    (MerklePrefixCoins.atomGame (keys (gen r) gen (t ∘ address d)) serial sign (attach A)).map (test P)

theorem mixture (gen : Coins → K × S) (serial : K → W) (sign : S → I q → W → C) (d Q : ℕ)
    (U : Client q K W C) (tables : PMF (Addr d (I q) → Coins)) (P : (K × Forgery (I q) K W C) × Log (I q) W → Prop) :
    eventGame gen serial sign d (fun pk => online d (U pk) Q) tables P =
    (iid (uniformOfFintype (Fin d → I q)) Q).bind fun t =>
      eventGame gen serial sign d (fun pk => schedule (U pk) (paths t)) tables P := by
  unfold eventGame
  rw [PMF.bind_comm (iid _ Q)]
  apply bind_congr_on_support;intro r _
  rw [PMF.bind_comm (iid _ Q)]
  apply bind_congr_on_support;intro tab _
  simp only [MerklePrefixCoins.atomGame,attach,ProbOracleComp.runWith_map,coupling,PMF.map_bind]

theorem charge {T : Type} [Fintype T] (μ : PMF T) (f g : T → PMF Bool) (bad : T → Prop)
    (same : ∀ t, ¬bad t → f t=g t) :
    ((μ.bind f) true).toReal ≤ ((μ.bind g) true).toReal + prob μ bad := by
  classical
  rw [bind_apply_toReal,bind_apply_toReal,prob,toOuterMeasure_apply_toReal,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro t _
  by_cases h : bad t
  · simp only [Set.mem_setOf_eq,h,if_true]
    have ht : (f t true).toReal≤1 := (ENNReal.toReal_mono (by simp) ((f t).coe_le_one true)).trans_eq (by simp)
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a:=μ t)) (ENNReal.toReal_nonneg (a:=g t true)),
      mul_le_mul_of_nonneg_left ht (ENNReal.toReal_nonneg (a:=μ t))]
  · simp [h,same t h]

theorem security (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I q → W → C)
    (verify : K → I q → W → C → Prop) (U : Client q K W C) (prf : PMF (Addr d (I q) → Coins)) :
    let A := fun pk => online d (U pk) Q
    let D := distinguish gen serial sign d Q verify A
    ((eventGame gen serial sign d A prf (fresh serial verify d)) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (Q*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (Q*d) serial sign verify A) true).toReal +
      Q.choose 2 / (q:ℝ)^d := by
  intro A D
  have hg := MerkleDerivationGame.security gen fallback d Q hd serial hinj sign verify A prf
  have hb := MerkleSignatureLeaves.random_leaf_collision q d Q
  let R := fun t : Fin Q → Fin d → I q => real gen serial sign d verify U (paths t) prf
  let G := fun t : Fin Q → Fin d → I q => scheme gen serial sign d Q verify (fun pk => schedule (U pk) (paths t)) prf
  have eq (t : Fin Q → Fin d → I q) (h : ¬¬ Function.Injective t) : R t=G t := by
    classical
    have hi := Classical.not_not.mp h
    have hn : (paths t).Nodup := List.nodup_ofFn_ofInjective (fun _ _ he => hi (List.ofFn_injective he))
    have hl : ∀ p∈paths t,p.length=d := by simp [paths,List.mem_ofFn]
    simpa [R,G,paths] using freshLaw gen serial sign d verify U (paths t) hl hn prf
  have hc := charge (iid (uniformOfFintype (Fin d → I q)) Q) R G (fun t => ¬Function.Injective t) eq
  change ((eventGame gen serial sign d A prf (accepts serial verify d Q)) true).toReal ≤ _ at hg
  rw [mixture] at hg ⊢
  exact le_trans hc (add_le_add hg hb)

end Foundations.MerkleBirthdayGame

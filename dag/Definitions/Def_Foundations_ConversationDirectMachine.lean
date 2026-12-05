import Definitions.Def_Foundations_ConversationPublicStart

/-! # The direct impersonator constructed from an eavesdropper

The first tape needs only the public key. It synthesizes all simulated
views and calls the original commitment algorithm once. The response tape
accepts the real verifier challenge and the private state from that call. -/
set_option maxHeartbeats 2000000
namespace Foundations.ConversationDirectMachine
open SigabaNeo Cslib Crypto.Protocols.SigmaProtocol Probability Probability.PMF
open SigmaCompose SigmaIdentification ConversationNativeBound ConversationIDBounds ConversationBatch
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
variable {Q : ℕ} (P : Protocol C X Y T Z) (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z)

structure Ports where
  key : Y → W
  view : T × C × Z → W
  privateState : W → T × A.State
  responseInput : A.State → C → W
  responseOutput : W → Z
  law : Y → PMF (T × C × Z)
  simTape : Machine
  firstTape : Machine
  responseTape : Machine
  width : ℕ
  fits : simTape.time ≤ width
  keyfits : ∀ y,(key y).length ≤ width
  sample : ∀ y,simTape.run (key y) = (law y).map view
  first : ∀ y vs,(firstTape.run (encodeTuple ([key y,[]]++(List.ofFn vs).map view))).map privateState =
    A.commit (y,vs)
  response : ∀ s c,(responseTape.run (responseInput s c)).map responseOutput = A.respond s c

variable {A} (B : Ports A)
noncomputable def first := ConversationQueue.machine B.simTape B.simTape B.firstTape B.width 0 Q
noncomputable def adversary : Impersonator Y T C Z where
  State := A.State
  commit y := ((first B).run (encodeTuple [B.key y,[]])).map B.privateState
  respond s c := (B.responseTape.run (B.responseInput s c)).map B.responseOutput

theorem first_run (y : Y) : (adversary B).commit y = (iid (B.law y) Q).bind (fun v => A.commit (y,v)) := by
  change (((first B).run _).map _) = _
  rw [first,ConversationQueue.law _ _ _ _ _ _ _ _ B.fits B.fits (B.keyfits y) (by simp)]
  simp only [
    TranscriptHybrid.draws,List.append_nil,B.sample,ConversationPublicStart.tuples,iid_map,PMF.bind_map,
    PMF.map_bind,Function.comp_def]
  congr 1; funext v; simpa [Function.comp_def] using B.first y v

theorem closeness (keys : PMF (X × Y)) (ε : ℝ) (hh : ∀ y,dist (B.law y) (simulateConversation P.sim y) ≤ ε) :
    dist ((asSigma P).directAttack keys (adversary B)) ((asSigma P).directAttack keys (A.withSimulatedViews P.sim)) ≤ Q*ε := by
  unfold directAttack
  simp only [monad_bind_eq_bind,first_run,Impersonator.withSimulatedViews,PMF.bind_bind]
  apply ConversationHybridError.mix
  intro k
  simp only [adversary,B.response]
  simp only [monad_bind_eq_bind,PMF.bind_bind]
  let f := fun (v : Fin Q → T × C × Z) => (A.commit (k.2,v)).bind fun ts =>
    (uniformOfFintype C).bind fun c => (A.respond ts.2 c).bind fun z => PMF.pure ((asSigma P).verify k.2 ts.1 c z)
  change dist ((iid (B.law k.2) Q).bind f) ((iid (simulateConversation P.sim k.2) Q).bind f) ≤ _
  exact (dist_bind_le _ _ f).trans ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left (hh _) (Nat.cast_nonneg Q)))

theorem native_bound (keys : PMF (X × Y))
    {finish : X × Y → List (T × C × Z) → PMF Bool} (M : Components Q finish)
    (q t N L : ℕ) (δ : ℝ) (terminal : ∀ k vs,dist (finish k vs)
      (ComputationalViews.fromList Q (ComputationalViews.directTest P Q A k) vs) ≤ ε q t L)
    (hr : ∀ k,dist (M.real k) (real P k) ≤ ε q t N) (hs : ∀ k,dist (M.sim k) (sim P k) ≤ ε q t N)
    (hp : ∀ y,dist (B.law y) (simulateConversation P.sim y) ≤ ε q t N)
    (adv : ∀ i,|(game M keys (real P) i true).toReal-(game M keys (sim P) i true).toReal| ≤ δ) :
    ((asSigma P).eavesdropAttack keys Q A true).toReal ≤
      ((asSigma P).directAttack keys (adversary B) true).toReal + Q*ε q t N + Q*loss Q q t N L δ := by
  have h := ConversationIDBounds.eavesdrop P keys Q A M q t N L δ terminal hr hs adv
  have v := (abs_toOuterMeasure_toReal_sub_le_dist _ _ {true}).trans (closeness P B keys _ hp)
  rw [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton] at v
  linarith [(abs_le.mp v).1]

theorem uniform : ∃ K d : ℕ, ∀ {C Y T Z : Type} {Q : ℕ}
    (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z) (B : Ports A),
    (first B).cost+B.responseTape.cost ≤ K*(B.width+Q+2*B.simTape.cost+B.firstTape.cost+1)^d+B.responseTape.cost := by
  obtain ⟨K,d,h⟩ := ConversationQueue.uniform
  refine ⟨K,d,?_⟩
  intro C Y T Z Q A B
  apply Nat.add_le_add_right
  apply (h ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

end Foundations.ConversationDirectMachine

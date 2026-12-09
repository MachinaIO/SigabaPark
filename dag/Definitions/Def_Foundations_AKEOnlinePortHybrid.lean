import Definitions.Def_Foundations_AKETicketRecipientPort

/-! Endpoints and losses of the registered-recipient hybrid in the actual
OnlineTTP game. A selected encryption port covers an entire issuer call,
including malformed requests and calls with a missing identity. -/
namespace Foundations.AKEOnlinePortHybrid
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEJournalHost AKETicketJournal AKEOnlineHybridIssuer AKETicketUserHybrid
open AKEOnlineCipherHybrid AKEWireCheck

def At (T j : ℕ) (s : Store) (target : Keys) :=
  ∀ id u, s.registry.lookup id=some u → id∈s.honest → slot T s id=j → u.enc=target.enc

noncomputable def call (g : Scheme) (T n j : ℕ) (O : AKETicketCPA.LR) (w : W) (s : Store) (book : Book) :=
  issueWith g T n (AKETicketRecipientPort.pair g T j s O) w s book

theorem issuer_law (g : Scheme) (T n j : ℕ) (target : Keys) (b : Bool) (w : W) (s : Store) (book : Book)
    (dom : g.keyLen∈g.cipher.msgLens) (selected : At T j s target) :
    call g T n j (AKETicketCPA.oracle g target b) w s book =
      AKETicketUserHybrid.issuer g T n (AKETicketRecipientPort.stageIndex j b) w s book := by
  unfold call AKETicketUserHybrid.issuer issueWith
  congr 1
  split
  next p q left right parse =>
    split
    · split
      next u v hu hv =>
        rw [AKETicketRecipientPort.pair_law _ _ _ _ _ _ _ _ _ _ _ _ dom (selected _ _ hu) (selected _ _ hv)]
      all_goals rfl
    · rfl
  all_goals rfl

noncomputable def miss (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (b : Bool) (params : W) :=
  prob (AKETicketGuard.monitor g n A C pf b false params) (fun r => r.2.2=true)
noncomputable def hops (g : Scheme) (n : ℕ) (A : Machine 7) (pf : Partner) (b : Bool) (params : W) :=
  ∑ j∈Finset.range (A.time+1),|probability g n j pf b A params-probability g n (j+1) pf b A params|

theorem game_loss (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner) (params : W) :
    advantage (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static A params ≤
      miss g n A C pf false params + hops g n A pf false params +
      advantage (machine g A.time n true true) pf (uniformWord g.keyLen) static A params +
      hops g n A pf true params + miss g n A C pf true params := by
  let real := fun b => prob (experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static b A params) (·=[true])
  let safe := fun b => prob (experiment (machine g A.time n false false) pf (uniformWord g.keyLen) static b A params) (·=[true])
  let dummy := fun b => prob (experiment (machine g A.time n true true) pf (uniformWord g.keyLen) static b A params) (·=[true])
  have bad (b : Bool) : |real b-safe b| ≤ miss g n A C pf b params := by
    have h := AKETicketRefusal.gap g n A C pf b params
    rw [experiment_eq g n A C pf b params] at h
    simpa only [real,safe,ElGamal.prob_eq_true,miss] using h
  have switch (b : Bool) : |safe b-dummy b|≤hops g n A pf b params := loss g n pf b A params
  change |real false-real true|≤_+_+|dummy false-dummy true|+_+_
  have a := abs_sub_le (real false) (safe false) (real true)
  have c := abs_sub_le (safe false) (dummy false) (real true)
  have d := abs_sub_le (dummy false) (dummy true) (real true)
  have e := abs_sub_le (dummy true) (safe true) (real true)
  rw [abs_sub_comm (dummy true) (safe true),abs_sub_comm (safe true) (real true)] at e
  linarith [bad false,bad true,switch false,switch true]
end Foundations.AKEOnlinePortHybrid

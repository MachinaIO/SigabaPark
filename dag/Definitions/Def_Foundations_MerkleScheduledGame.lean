import Definitions.Def_Foundations_MerkleDerivationGame

/-! # Merkle signing with a bounded schedule of nonce paths

The signer consumes one path per request and reports exhaustion to its caller.
A schedule of distinct paths gives nonce consistency on every supported run.
Fresh-message forgery can therefore be tested directly in the derived game. -/
namespace Foundations.MerkleScheduledGame
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleSlotExperiment
open MerkleIndexedForger MerkleTranscriptAtom MerkleSlotExtraction MerklePrefixGame MerkleDerivationGame
variable {I K S W C Coins α : Type}
abbrev User (I K W C α : Type) := ProbOracleComp (fun _ : W => Option (List I × PathSig K C)) α

def schedule (A : User I K W C α) (slots : List (List I)) : ProbOracleComp (SignReply I W K C) α :=
  match A with
  | .pure a => pure a
  | .liftBind (.inl n) k => ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => schedule (k i) slots
  | .liftBind (.inr m) k =>
    match slots with
    | [] => schedule (k none) []
    | p::ps => ProbOracleComp.query (m,p) >>= fun a => schedule (k (some (p,a))) ps

theorem used (f : Log I W → W × List I → PathSig K C) (A : User I K W C α)
    (slots : List (List I)) (past : Log I W) (out : α) (log : Log I W)
    (h : (out,log)∈(ProbOracleComp.runWith (logger f) (schedule A slots) past).support) :
    ∃ tail,log.map Prod.fst ++ tail=past.map Prod.fst ++ slots := by
  induction A using ProbOracleComp.induction generalizing past slots with
  | pure a =>
    rw [show schedule (pure a : User I K W C α) slots = pure a from schedule.eq_1 ..,ProbOracleComp.runWith_pure] at h
    simp at h
    exact ⟨slots,by rw [h.2]⟩
  | sample_bind n k ih =>
    change (out,log)∈(ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) past).support at h
    rw [ProbOracleComp.runWith_sample_bind,PMF.mem_support_bind_iff] at h
    obtain ⟨i,_,hi⟩ := h
    exact ih i slots past hi
  | query_bind m k ih =>
    cases slots with
    | nil => exact ih none [] past h
    | cons p ps =>
      change (out,log)∈(ProbOracleComp.runWith _ (ProbOracleComp.query (m,p) >>= _) past).support at h
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,logger,PMF.pure_bind] at h
      obtain ⟨tail,eq⟩ := ih _ ps _ h
      exact ⟨tail,by simpa using eq⟩

def fresh (serial : K → W) (verify : K → I → W → C → Prop) (d : ℕ)
    (o : (K × Forgery I K W C) × Log I W) :=
  let (pk,m,p,cs,last) := o.1
  p.length=d ∧ (∀ e∈o.2,e.2≠m) ∧ check serial verify m pk p cs last

noncomputable def real [DecidableEq I] [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C) (d : ℕ)
    (verify : K → I → W → C → Prop) (U : K → User I K W C (Forgery I K W C))
    (slots : List (List I)) (tables : PMF (Addr d I → Coins)) :=
  (uniformOfFintype Coins).bind fun r => tables.bind fun t =>
    (MerklePrefixCoins.atomGame (keys (gen r) gen (t ∘ address d)) serial sign
      (attach (fun pk => schedule (U pk) slots))).map (test (fresh serial verify d))

theorem freshLaw [DecidableEq I] [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (serial : K → W) (sign : S → I → W → C) (d : ℕ)
    (verify : K → I → W → C → Prop) (U : K → User I K W C (Forgery I K W C))
    (slots : List (List I)) (depth : ∀ p∈slots,p.length=d) (uniq : slots.Nodup)
    (tables : PMF (Addr d I → Coins)) :
    real gen serial sign d verify U slots tables =
      scheme gen serial sign d slots.length verify (fun pk => schedule (U pk) slots) tables := by
  classical
  unfold real scheme evaluate
  apply bind_congr_on_support;intro r _
  apply bind_congr_on_support;intro t _
  apply map_congr_on_support
  rintro ⟨⟨pk,m,p,cs,last⟩,l⟩ hl
  simp only [MerklePrefixCoins.atomGame,attach,ProbOracleComp.runWith_map,PMF.mem_support_map_iff] at hl
  obtain ⟨⟨z,l'⟩,hz,eq⟩ := hl
  cases eq
  obtain ⟨tail,he⟩ := used _ _ slots [] _ _ hz
  simp only [List.map_nil,List.nil_append] at he
  have hn := uniq
  rw [← he,List.nodup_append] at hn
  have con (e : List I × W) (h : e∈l') (e' : List I × W) (h' : e'∈l') (ee : e.1=e'.1) : e.2=e'.2 := by
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hn.1 h h' ee)
  have len : l'.length≤slots.length := by rw [← he,List.length_append,List.length_map];omega
  have dep (e : List I × W) (h : e∈l') : e.1.length=d := depth _ (by rw [← he];exact List.mem_append_left _ (List.mem_map_of_mem h))
  simp only [fresh,accepts,test]
  apply (show ∀ {P R : Prop} {i : Decidable P} {j : Decidable R}, (P ↔ R) → @decide P i = @decide R j from by
    intro P R i j eq
    cases i <;> cases j <;> simp_all)
  constructor
  · rintro ⟨hp,hm,hv⟩
    exact ⟨len,dep,hp,hm,hv,con⟩
  · rintro ⟨_,_,hp,hm,hv,_⟩
    exact ⟨hp,hm,hv⟩

theorem security [DecidableEq I] [Fintype I] [Fintype Coins] [Nonempty Coins]
    (gen : Coins → K × S) (fallback : K × S) (d : ℕ) (hd : 0<d)
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (U : K → User I K W C (Forgery I K W C))
    (slots : List (List I)) [NeZero (slots.length*d)] (depth : ∀ p∈slots,p.length=d) (uniq : slots.Nodup)
    (prf : PMF (Addr d I → Coins)) :
    let A := fun pk => schedule (U pk) slots
    let D := distinguish gen serial sign d slots.length verify A
    ((real gen serial sign d verify U slots prf) true).toReal ≤
      |((experiment prf D) true).toReal-((experiment (uniformOfFintype _) D) true).toReal| +
      (slots.length*d : ℕ)*((MerkleIndexedGame.signatureGame gen fallback (slots.length*d) serial sign verify A) true).toReal := by
  rw [freshLaw gen serial sign d verify U slots depth uniq]
  exact MerkleDerivationGame.security gen fallback d slots.length hd serial hinj sign verify _ prf

end Foundations.MerkleScheduledGame

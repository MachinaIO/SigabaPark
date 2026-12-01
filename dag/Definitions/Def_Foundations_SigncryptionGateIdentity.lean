import Definitions.Def_Foundations_SigncryptionGateMachine

/-! # Exact admission synchronization with the chosen-identity ROM game
Framing makes every successful selection reply nonempty, including when both
public keys are empty. Failed selections and repeated selections leave the
existing admission state intact. The protected port stays closed until the
actual signcryption challenger has selected its pair. -/
namespace Foundations.SigncryptionGateIdentity
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionGateTape
def lifted (s : Joint) := (s.1.ids.isSome,s)
def select {n : ℕ} (channel : Fin n → Fin 5) : Fin (n+1) → Bool :=
  Fin.lastCases false (fun j => decide (channel j=selectOp))
def permit {n : ℕ} (channel : Fin n → Fin 5) : Fin (n+1) → Bool :=
  Fin.lastCases true (fun j => decide (channel j=selectOp))

theorem flagStep (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (cca forward bit : Bool) (q : Fin 5 × Word) (s : Joint) (z : Word × Joint)
    (hz : z∈(ROMSigncryption.handler h p i cca forward bit q s).support) :
    z.2.1.ids.isSome=admit (decide (q.1=selectOp)) s.1.ids.isSome z.1 := by
  by_cases op : q.1=selectOp
  · simp only [ROMSigncryption.handler,op,if_true] at hz
    split at hz
    next S R ids parse =>
      split at hz
      · obtain ⟨ks,_,rest⟩ := (PMF.mem_support_bind_iff ..).mp hz
        obtain ⟨kr,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp rest
        cases forward <;> simp [admit,op,ids,SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
      · rw [PMF.mem_support_pure_iff] at hz; simp [hz,admit]
    next => rw [PMF.mem_support_pure_iff] at hz; simp [hz,admit]
  · simp only [ROMSigncryption.handler,op,if_false] at hz
    simp only [op,decide_false,admit,Bool.false_and,Bool.or_false]
    repeat' first
      | split at hz
      | (rw [PMF.mem_support_pure_iff] at hz; exact congrArg (fun r : Word × Joint => r.2.1.ids.isSome) hz)
      | (obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;rfl)

theorem game {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (L : ℕ) (A : Machine (n+1)) (input : Word) (s : Joint)
    (Good : Joint → Prop) (start : Good s)
    (cap : ∀ q t,Good t → ∀ z∈(ordinary h p i channel cca forward bit q t).support,Good z.2 ∧ z.1.length≤L) :
    (A.runWith (ordinary h p i channel cca forward bit) input s).map (Prod.map id lifted) =
    A.runWith (SigncryptionGateMachine.host (permit channel) (select channel) L
      (ordinary h p i channel cca forward bit)) input (lifted s) := by
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ lifted Good
    (fun q t ht w v hm => (cap q t ht (w,v) hm).1) _ _ s start
  rintro ⟨j,q⟩ t ht
  induction j using Fin.lastCases with
  | last =>
    simp only [SigncryptionGateMachine.host,SigncryptionGatePort.step,permit,select,Fin.lastCases_last,
      Bool.true_or,ite_true,lifted]
    apply Probability.PMF.map_congr_on_support
    intro r hr
    have le := (cap (Fin.last n,q) t ht r hr).2
    simp only [ordinary,Fin.lastCases_last,liftGame] at hr
    obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp [Prod.map,admit,List.take_of_length_le le,lifted]
  | cast j =>
    let op := channel j
    by_cases yes : op=selectOp ∨ t.1.ids.isSome=true
    · have active : (decide (channel j=selectOp) || t.1.ids.isSome)=true := by simpa [op] using yes
      simp only [SigncryptionGateMachine.host,SigncryptionGatePort.step,permit,select,Fin.lastCases_castSucc,lifted,active,ite_true]
      apply Probability.PMF.map_congr_on_support
      intro r hr
      have le := (cap (j.castSucc,q) t ht r hr).2
      have actual := flagStep h p i cca forward bit (channel j,q) t r (by simpa [ordinary] using hr)
      simp [Prod.map,lifted,List.take_of_length_le le,actual]
    · have no : channel j≠selectOp := fun eq => yes (.inl eq)
      have ids : t.1.ids=none := by cases eq : t.1.ids <;> simp_all
      have idle : ordinary h p i channel cca forward bit (j.castSucc,q) t=PMF.pure ([],t) := by
        simp [ordinary,ROMSigncryption.handler,no,ids]
      simp [SigncryptionGateMachine.host,SigncryptionGatePort.step,permit,select,idle,no,lifted,ids]
end Foundations.SigncryptionGateIdentity

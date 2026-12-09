import Definitions.Def_Foundations_RejectionBudget

/-! The admitted encryption branch of the ciphertext-integrity reduction,
Boneh–Shoup Theorem 9.1. Read the canonical two-frame query and forward exactly
the selected plaintext. Save each host ciphertext before resuming the caller. -/
namespace Foundations.RejectionSelected
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (staged cap save save_lf ports)

/-- Read the selected frame. The left branch discards the remainder and the
right branch clears the first plaintext before reading the second. -/
def select (b : Bool) (Q : ℕ) : Prog 6 :=
  .prim (.copy 5 0) ⨾ rdN 3 5 4 (Q+1) ⨾
    (if b then .prim (.clear 3) ⨾ rdN 3 5 4 (Q+1) else Prog.nop 3) ⨾
    .prim (.clear 5)

def prepare (b : Bool) (Q L : ℕ) : Prog 6 :=
  select b Q ⨾ frmN 4 3 Q ⨾ NumberKit.emitW 4 (List.replicate L true)

theorem lf (b : Bool) (Q L : ℕ) : (prepare b Q L).LoopFree := by
  cases b <;> simp [prepare,select,LoopFree,lf_rdN,lf_frmN,DHM.lf_emitW,Prog.nop]

theorem cf (b : Bool) (Q L : ℕ) : (prepare b Q L).CoinFree := by
  have h1 := cf_rdN (3 : Fin 6) 5 4 (Q+1)
  have h2 := cf_frmN (4 : Fin 6) 3 Q
  have h3 := NumberKit.coinFree_emitW (4 : Fin 6) (List.replicate L true)
  cases b <;> simp_all [prepare,select,CoinFree,coinFreeB,Prog.nop]

theorem run_select (b : Bool) (Q : ℕ) (m₀ m₁ log : List Bool)
    (h₀ : m₀.length ≤ Q) (h₁ : m₁.length ≤ Q) :
    let q := encodeTuple [m₀,m₁]
    (select b Q).run (Inline.layout (m := 3) q [] log) =
      Function.update (Inline.layout (m := 3) q [] log) 3 (if b then m₁ else m₀) := by
  dsimp only
  simp only [select,run_seq,run_prim]
  rw [run_rdN (by decide) (by decide) (by decide) m₀ (MultiTapeTM.frame m₁) _ _
    (by simp [Prim.apply,Inline.layout,Prog.encodeTuple_cons,Prog.encodeTuple_nil])
    (by simp [Prim.apply,Inline.layout]) (by omega)]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,run_nop,run_seq,run_prim]
  · funext i; fin_cases i <;> simp [Prim.apply,Inline.layout]
  · rw [run_rdN (by decide) (by decide) (by decide) m₁ [] _ _
      (by simp [Prim.apply]) (by simp [Prim.apply,Inline.layout]) (by omega)]
    funext i; fin_cases i <;> simp [Prim.apply,Inline.layout]

theorem run_prepare (b : Bool) (Q L : ℕ) (m₀ m₁ log : List Bool)
    (h₀ : m₀.length ≤ Q) (h₁ : m₁.length ≤ Q) :
    let q := encodeTuple [m₀,m₁]
    (prepare b Q L).run (Inline.layout (m := 3) q [] log) =
      staged q log (if b then m₁ else m₀) L := by
  dsimp only
  have hm : (if b then m₁ else m₀).length ≤ Q := by cases b <;> assumption
  rw [prepare,run_seq,run_select b Q m₀ m₁ log h₀ h₁,run_seq,run_frmN (by decide) _ _
    (by simpa using hm),NumberKit.run_emitW]
  funext i; fin_cases i <;> simp [staged,Inline.layout]

noncomputable def clock (b : Bool) (Q L B : ℕ) :=
  (prepare b Q L).timeBoundT (fun _ => cap Q L B) + queryTime Q L +
    (save L B).timeBoundT (fun _ => cap Q L B)

noncomputable def routine (b : Bool) (Q L B : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (prepare b Q L)) 0 ports (.prog (save L B)) (clock b Q L B)

theorem realizes {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (b : Bool) (Q L B : ℕ) (m₀ m₁ : List Bool) (cs : List (List Bool))
    (hq : (encodeTuple [m₀,m₁]).length ≤ Q) (hl : (encodeTuple cs).length ≤ B)
    (hc : ∀ u, ∀ r ∈ (O (0,if b then m₁ else m₀) u).support, r.1.length ≤ L) :
    Relay.FwdRuns O (routine b Q L B) (Inline.layout (m := 3) (encodeTuple [m₀,m₁]) [] (encodeTuple cs))
      (fun u => (O (0,if b then m₁ else m₀) u).map fun r =>
        (Inline.layout (encodeTuple [m₀,m₁]) r.1 (encodeTuple (r.1 :: cs)),r.2)) := by
  have sz := hq
  simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame] at sz
  have h₀ : m₀.length ≤ Q := by omega
  have h₁ : m₁.length ≤ Q := by omega
  exact RejectionForward.forwardLaw O Q L B _ _ cs (prepare b Q L) (lf ..) (cf ..)
    (run_prepare b Q L m₀ m₁ _ h₀ h₁) hq (by cases b <;> assumption) hl hc

def prepBound (Q L : ℕ) := 21*Q + L + 28

theorem count_le (b : Bool) (Q L : ℕ) : (prepare b Q L).pcount ≤ prepBound Q L := by
  cases b <;> simp [prepare,select,pcount,pcount_rdN,pcount_frmN,DHM.pcount_emitW,prepBound,Prog.nop] <;> omega

theorem resources (b : Bool) (Q L B : ℕ) :
    (routine b Q L B).time ≤ RejectionForward.work (prepBound Q L) (cap Q L B) + queryTime Q L +
      RejectionForward.work (RejectionForward.saveCount L B) (cap Q L B) ∧
    Fintype.card (routine b Q L B).State ≤ 60*(prepBound Q L + RejectionForward.saveCount L B)+12 := by
  have h := count_le b Q L
  have hs := (RejectionForward.pcounts Q L B).2
  constructor
  · change clock b Q L B ≤ _
    unfold clock RejectionForward.work
    have hp := (timeBoundT_le_pcount _ (lf b Q L) (fun _ => cap Q L B) (fun _ => le_refl _)).trans
      (Nat.mul_le_mul h (show 2 * (cap Q L B + (prepare b Q L).pcount) + 5 ≤
        2 * (cap Q L B + prepBound Q L) + 5 by omega))
    have ht := timeBoundT_le_pcount _ (save_lf L B) (fun _ => cap Q L B) (fun _ => le_refl _)
    rw [hs] at ht
    omega
  · rw [routine,states_seqQ]
    change (prepare b Q L).size + 12 + (save L B).size ≤ _
    have hp := DHM.size_le_of_loopFree (lf b Q L)
    have ht := DHM.size_le_of_loopFree (save_lf L B)
    rw [hs] at ht
    omega

end Foundations.RejectionSelected

import Definitions.Def_Foundations_SigChallengeIDControlPorts
import Definitions.Def_Foundations_SigChallengeIDSession

/-! # Allocating indexed prover and verifier sessions

Attack Game 18.3 numbers sessions by all previous allocations, including
closed ones. The physical occupancy word has one bit per such slot. This
six-tape routine emits the framed index and opening message and sets the new
slot live. The caller supplies the empty prover message or the sampled
verifier challenge and performs the protocol's permission check.
-/
namespace Foundations.SigChallengeIDSlotOpening
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM Cslib
open SigChallengeIDControlPorts (W port realizes)
abbrev bank := SigChallengeIDControlPorts.tapes

/-- The occupancy projection retains closed elements in their original slots. -/
def bits {α : Type} (slots : List (Option α)) : W := slots.map Option.isSome

def countP : ℕ → Prog 6
  | 0 => Prog.nop 3
  | k+1 => .ifBlank 3 (Prog.nop 3)
      (.prim (.tail 3) ⨾ .prim (.snoc 1 true) ⨾ .prim (.snoc 1 true) ⨾ countP k)

def tally (u : W) := (unary u.length).flatMap (fun b => [true,b])

theorem count_law (k : ℕ) (s : Store 6) (h : (s 3).length≤k) :
    (countP k).run s=Function.update (Function.update s 1 (s 1 ++ tally (s 3))) 3 [] := by
  induction k generalizing s with
  | zero =>
    have z : s 3=[] := List.length_eq_zero_iff.mp (by omega)
    rw [countP,run_nop,z]
    funext i; fin_cases i <;> simp [tally,unary,z]
  | succ k ih =>
    rw [countP,run_ifBlank]
    split
    next hz => rw [run_nop,hz]; funext i; fin_cases i <;> simp [tally,unary,hz]
    next hz =>
      obtain ⟨b,bs,hb⟩ := List.exists_cons_of_ne_nil hz
      simp only [run_seq,run_prim,Prim.apply]
      rw [ih _ (by simp [hb] at *; omega)]
      funext i
      by_cases e : i=1 <;> by_cases f : i=3 <;>
        simp_all [Function.update_apply,tally,unary,List.replicate_succ,List.append_assoc]

def program (B : ℕ) : Prog 6 :=
  .prim (.copy 3 2) ⨾ countP B ⨾ .prim (.snoc 1 false) ⨾  .prim (.copy 4 0) ⨾ frmN 1 4 B ⨾ .prim (.snoc 2 true)

theorem program_law (q v : W) (B : ℕ) (hq : q.length≤B) (hv : v.length≤B) :
    (program B).run (bank q [] v)=bank q (encodeTuple [unary v.length,q]) (v++[true]) := by
  rw [program,run_seq,run_prim,run_seq,count_law _ _ (by simpa [Prim.apply,bank,SigChallengeIDControlPorts.tapes,Inline.layout] using hv)]
  simp only [run_seq,run_prim,Prim.apply]
  rw [run_frmN (by decide) _ _ (by simpa [bank,SigChallengeIDControlPorts.tapes,Inline.layout] using hq)]
  funext i; fin_cases i <;> simp [bank,SigChallengeIDControlPorts.tapes,Inline.layout,encodeTuple_cons,encodeTuple_nil,tally,MultiTapeTM.frame,List.append_assoc]

theorem count_shape (k : ℕ) : (countP k).LoopFree ∧ (countP k).CoinFree := by
  induction k with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    exact ⟨⟨trivial,trivial,trivial,trivial,ih.1⟩,by simpa [countP,CoinFree,coinFreeB,Prog.nop] using ih.2⟩

theorem shape (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree := by
  have a := (count_shape B).2
  have b := cf_frmN (1:Fin 6) 4 B
  refine ⟨⟨trivial,(count_shape B).1,trivial,trivial,lf_frmN ..,trivial⟩,?_⟩
  simp only [CoinFree] at *
  simp [program,coinFreeB, *]

theorem count_size (B : ℕ) : (countP B).pcount≤5*B+1 := by
  induction B with
  | zero => decide
  | succ B ih => simp [countP,pcount,Prog.nop]; omega

theorem size (B : ℕ) : (program B).pcount≤16*(B+1) := by
  have h := count_size B
  simp [program,pcount,pcount_frmN];omega

theorem allocates {ops : ℕ} {U α : Type} (O : Fin ops × W → StateT U PMF W)
    (slots : List (Option α)) (entry : α) (msg : W) (B : ℕ)
    (hs : slots.length≤B) (hm : msg.length≤B) :
    Relay.FwdRuns O (port ops (program B) B) (bank msg [] (bits slots))
      (fun u => PMF.pure (bank msg (encodeTuple [unary slots.length,msg]) (bits (slots++[some entry])),u)) := by
  apply realizes O _ (shape B).1 (shape B).2 _ _ _ _ _ hm (by simpa [bits] using hs)
  simpa [bits] using program_law msg (bits slots) B hm (by simpa [bits] using hs)

end Foundations.SigChallengeIDSlotOpening

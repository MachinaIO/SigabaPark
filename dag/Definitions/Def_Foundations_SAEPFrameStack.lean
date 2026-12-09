import Definitions.Def_Foundations_SAEPNaturalDescent
import Definitions.Def_Foundations_OAEPPairExtractor

/-! # Native push and pop for bounded Euclidean return frames
A frame contains the reflection flag, interval endpoint, modulus,
normalized slope and offset. The newest frame is first on the tape. -/
namespace Foundations.SAEPFrameStack
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ElGamalM GGMHM GlueP

structure Frame where
  flip : Bool
  k : ℕ
  n : ℕ
  s : ℕ
  c : ℕ

def pack (W : ℕ) (f : Frame) := encodeTuple [[f.flip],RSA.natWord W f.k,RSA.natWord W f.n,
  RSA.natWord W f.s,RSA.natWord W f.c]
def tape (W : ℕ) (stack : List Frame) := encodeTuple (stack.map (pack W))

theorem frame_size (W : ℕ) (f : Frame) : (pack W f).length=8*W+7 := by
  simp [pack,encodeTuple,RSA.natWord];omega

theorem stack_size (W : ℕ) (stack : List Frame) : (tape W stack).length=stack.length*(16*W+15) := by
  induction stack with
  | nil => simp [tape,encodeTuple_nil]
  | cons f st ih =>
    change (MultiTapeTM.frame (pack W f)++tape W st).length=_
    simp [frame_size,ih,Nat.add_mul];ring

noncomputable def push (L : ℕ) := OAEPPairExtractor.router true L
def popCode (L : ℕ) : Prog 42 := rdN 1 0 39 (L+1) ⨾ frmL 41 L [1,0]
noncomputable def pop (L : ℕ) := pM (popCode L) L

theorem push_law (L W : ℕ) (f : Frame) (stack : List Frame)
    (fit : (encodeTuple [tape W stack,pack W f]).length≤L) :
    (push L).run (encodeTuple [tape W stack,pack W f])=PMF.pure (tape W (f::stack)) := by
  simpa [push,tape,encodeTuple_cons] using OAEPPairExtractor.route_law true L (tape W stack) (pack W f) fit

theorem pop_law (L W : ℕ) (f : Frame) (stack : List Frame) (fit : (tape W (f::stack)).length≤L) :
    (pop L).run (tape W (f::stack))=PMF.pure (encodeTuple [pack W f,tape W stack]) := by
  have hf := fit
  change (MultiTapeTM.frame (pack W f)++tape W stack).length≤L at hf
  simp only [List.length_append,length_frame] at hf
  rw [pop,run_pM _ (show (popCode L).LoopFree from ⟨lf_rdN ..,lf_frmL ..⟩)
    (show (popCode L).CoinFree from Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,cf_frmL ..⟩) _ _ fit]
  rw [popCode,run_seq,run_rdN (by decide : (1:Fin 42)≠0) (by decide) (by decide) (pack W f) (tape W stack)
    _ _ (by simp [inputStore,tape,encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by simp [inputStore];omega)]
  simp [inputStore]

theorem uniform : ∃ K d : ℕ,∀ L,(push L).cost+(pop L).cost≤K*(L+1)^d := by
  refine ⟨2*KM*100^2,2,?_⟩
  intro L
  have a := OAEPPairExtractor.route_cost true L
  have b : (pop L).cost≤KM*(100*(L+1))^2 := by
    apply (cost_pM_le (popCode L) ⟨lf_rdN ..,lf_frmL ..⟩ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [popCode,pcount,pcount_rdN,pcount_frmL];omega
  change (OAEPPairExtractor.router true L).cost+_≤_
  exact (Nat.add_le_add a b).trans_eq (by ring)
end Foundations.SAEPFrameStack

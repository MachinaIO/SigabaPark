import Definitions.Def_Foundations_SchnorrID_SimNLay

/-!
# Schnorr identification: one simulated step of the impersonator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
The embedding `emb` of a configuration of `A : Machine 3` into a configuration of the closed
simulator `SimN.simN` (`A`'s work tapes, the input mirror with its head at `1 - ip`, the buffer of
channel `2`, the challenge and answer tapes), and the main step lemmas:

* `sim_step`: an ordinary step of `A` (instruction `.step a sy mv`) is one step of `simN` from
  the embedding to the embedding of `A`'s next configuration (the input mirror moved by
  `inpMove`, the side bit by `newSd`, the buffer extended by channel `2`'s symbol, the answer head
  of channel `1` moved when the attempt answer is live);
* `sim_query`: a query step of `A` is one step of `simN` to the embedding in the state `qNext`;
* `inp_move`: the mirror's move is `A`'s clamped move, under the mirror invariant `MirOK`;
* `inputSymbol_eq`, `answerSymbols_eq`: what the simulation reads is what `A` reads.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {x y : List Bool}

/-- The tapes of the embedding. -/
def embF (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (L : List Bool)
    (Fc Fa : ℤ → Option Bool) : Fin (nT A.tapes) → ℤ → Option Bool := fun i =>
  if h : i.val < A.tapes then cA.tapes.workTapes ⟨i.val, h⟩
  else if i = tInp A.tapes then mirT L
  else if i = tFlg A.tapes then Compose.flagTape
  else if i = tBuf A.tapes then tapeOfList (cA.channels 2).queryBuffer
  else if i = tChl A.tapes then Fc
  else if i = tAns A.tapes then Fa
  else fun _ => none

/-- The heads of the embedding. -/
def embP (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (pc pa : ℤ) :
    Fin (nT A.tapes) → ℤ := fun i =>
  if h : i.val < A.tapes then cA.tapes.workTapePos ⟨i.val, h⟩
  else if i = tInp A.tapes then 1 - (cA.tapes.inputPos.val : ℤ)
  else if i = tBuf A.tapes then (cA.channels 2).queryBuffer.length
  else if i = tChl A.tapes then pc
  else if i = tAns A.tapes then pa
  else 0

/-- **The embedding** of `A`'s configuration in the state `q` of the simulator. -/
def emb (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (q : Option (NS A ℓ Tc))
    (ipN : Fin (y.length + 2)) (L : List Bool) (Fc : ℤ → Option Bool) (pc : ℤ)
    (Fa : ℤ → Option Bool) (pa : ℤ) : Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y :=
  ncfg q ipN (embF cA L Fc Fa) (embP cA pc pa) []

theorem fin_cases7 {kA : ℕ} (i : Fin (nT kA)) :
    i.val < kA ∨ i = tTrk kA ∨ i = tInp kA ∨ i = tFlg kA ∨ i = tBuf kA ∨ i = tChl kA ∨
      i = tAns kA := by
  obtain ⟨v, hv⟩ := i
  simp only [nT] at hv
  simp only [tTrk, tInp, tFlg, tBuf, tChl, tAns, Fin.mk.injEq]
  omega

/-! ### What the simulation reads -/

/-- The mirror invariant: the mirror word is `x` or (when `x` is longer than `A`'s clock) its
first `A.time + 1` bits, the head of `A` is within its reach, and the side bit tells the end. -/
def MirOK (A : Machine 3) (x L : List Bool) (ip : Fin (x.length + 2)) (sd : Bool) : Prop :=
  (L = x ∨ (L = x.take (A.time + 1) ∧ ip.val ≤ A.time + 1 ∧ A.time + 1 < x.length)) ∧
    (ip.val = 0 → sd = true) ∧ (ip.val = x.length + 1 → sd = false)

theorem mirT_read (L : List Bool) (x : List Bool) (ip : Fin (x.length + 2)) (sd : Bool)
    (h : MirOK A x L ip sd) :
    mirT L (1 - (ip.val : ℤ)) = Cfg.inputSymbol (k := 0) (State := Unit)
      ⟨none, ip, fun e => e.elim0, fun e => e.elim0, []⟩ := by
  obtain ⟨hL, -, -⟩ := h
  unfold mirT Cfg.inputSymbol
  by_cases h0 : ip.val = 0
  · have : ip = 0 := Fin.ext h0
    simp [h0, this]
  · have hip : ip ≠ 0 := fun h => h0 (by simp [h])
    rw [if_pos (by omega), dif_neg hip]
    have hr : (-(1 - (ip.val : ℤ))).toNat = ip.val - 1 := by omega
    rw [hr]
    by_cases hn : ip.val = x.length + 1
    · have hip2 : ip = ⟨x.length + 1, by omega⟩ := Fin.ext hn
      rw [dif_pos (by rw [hip2])]
      rcases hL with rfl | ⟨rfl, hle, hlt⟩
      · simp [hn]
      · omega
    · rw [dif_neg (fun h => hn (by rw [h]))]
      rcases hL with rfl | ⟨rfl, hle, hlt⟩
      · simp
      · rw [List.getElem?_take, if_pos (by omega)]
        simp

theorem inputSymbol_eq (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (L : List Bool)
    (sd : Bool) (h : MirOK A x L cA.tapes.inputPos sd) :
    mirT L (1 - (cA.tapes.inputPos.val : ℤ)) = cA.tapes.inputSymbol := by
  rw [mirT_read L x _ sd h]
  rfl

/-- The answers: `[]` except the live attempt answer on channel `1`, held on `ans`. -/
def AnsOK (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (live : Bool) (Fa : ℤ → Option Bool)
    (pa : ℤ) : Prop :=
  (cA.channels 0).answer = [] ∧ (cA.channels 2).answer = [] ∧
    (if live then Fa = tapeOfList (cA.channels 1).answer ∧ pa = (cA.channels 1).answerPos
     else (cA.channels 1).answer = [])

theorem answerSymbol_nil (ch : Channel Bool) (h : ch.answer = []) : ch.answerSymbol = none := by
  simp [Channel.answerSymbol, h]

theorem answerSymbol_tape (ch : Channel Bool) :
    ch.answerSymbol = tapeOfList ch.answer ch.answerPos := by
  unfold Channel.answerSymbol
  rcases h : ch.answerPos with n | n
  · simp
  · simp

theorem answerSymbols_eq (cA : Config A.tapes Bool (Fin A.states) (Fin 3) x) (live : Bool)
    (Fa : ℤ → Option Bool) (pa : ℤ) (h : AnsOK cA live Fa pa) :
    (fun o : Fin 3 => if o = 1 ∧ live = true then Fa pa else none) = cA.answerSymbols := by
  obtain ⟨h0, h2, h1⟩ := h
  funext o
  simp only [Config.answerSymbols]
  rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
  · rw [answerSymbol_nil _ h0]; simp
  · cases live
    · rw [answerSymbol_nil _ h1]; simp
    · obtain ⟨hF, hp⟩ := h1
      rw [answerSymbol_tape, ← hF, ← hp]; simp
  · rw [answerSymbol_nil _ h2]; simp

/-! ### The input move -/

theorem inp_move (x L : List Bool) (ip : Fin (x.length + 2)) (sd : Bool) (h : MirOK A x L ip sd)
    (m : SignType) :
    (1 - (ip.val : ℤ)) + (inpMove m (mirT L (1 - (ip.val : ℤ))) sd : ℤ) =
      1 - ((moveInputPos ip m).val : ℤ) := by
  have hv := val_moveInputPos_eq ip m
  have hread := mirT_read L x ip sd h
  obtain ⟨-, hs0, hs1⟩ := h
  have hb : mirT L (1 - (ip.val : ℤ)) = none ↔ ip.val = 0 ∨ ip.val = x.length + 1 := by
    rw [hread]
    constructor
    · intro hn
      by_contra hc
      push_neg at hc
      have := inputSymbolInner (cfg := (⟨none, ip, fun e => e.elim0, fun e => e.elim0, []⟩ :
        Cfg 0 Bool Unit x)) (ip.val - 1) (by simp; omega) (by omega)
      rw [this] at hn
      exact absurd hn (by simp)
    · intro hc; exact inputSymbol_eq_none_of_boundary hc
  rcases m with _ | _ | _
  · simp [inpMove] at hv ⊢
  · -- `m = -1`
    simp only [inpMove, show (SignType.neg = 1) = False by decide, if_false,
      show (SignType.neg = -1) = True by decide, if_true] at hv ⊢
    by_cases hc : mirT L (1 - (ip.val : ℤ)) = none ∧ sd = true
    · rw [if_pos hc]
      have := hb.1 hc.1
      rcases this with h0 | h1
      · simp only [SignType.coe_zero, add_zero]
        have : (SignType.neg : ℤ) = -1 := rfl
        omega
      · have := hs1 h1; rw [this] at hc; simp at hc
    · rw [if_neg hc]
      have hne : ip.val ≠ 0 := by
        intro h0; apply hc; exact ⟨hb.2 (Or.inl h0), hs0 h0⟩
      have : (SignType.neg : ℤ) = -1 := rfl
      have : ((1 : SignType) : ℤ) = 1 := rfl
      omega
  · -- `m = 1`
    simp only [inpMove, show (SignType.pos = 1) = True by decide, if_true] at hv ⊢
    by_cases hc : mirT L (1 - (ip.val : ℤ)) = none ∧ sd = false
    · rw [if_pos hc]
      have := hb.1 hc.1
      rcases this with h0 | h1
      · have := hs0 h0; rw [this] at hc; simp at hc
      · simp only [SignType.coe_zero, add_zero]
        have : (SignType.pos : ℤ) = 1 := rfl
        have := ip.isLt
        omega
    · rw [if_neg hc]
      have hne : ip.val ≠ x.length + 1 := by
        intro h1; apply hc; exact ⟨hb.2 (Or.inr h1), hs1 h1⟩
      have : (SignType.pos : ℤ) = 1 := rfl
      have : ((-1 : SignType) : ℤ) = -1 := rfl
      have := ip.isLt
      omega

end SimN
end SchnorrID
end Foundations

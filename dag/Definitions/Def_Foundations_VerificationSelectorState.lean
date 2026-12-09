import Definitions.Def_Foundations_VerificationSigningPort
import Definitions.Def_Foundations_VerificationSelectorDriver

/-! Private state and closed storage bounds for a combined native selector. -/
namespace Foundations.VerificationSelectorState
open SigabaNeo Cslib Turing VerificationReplay VerificationCapture
open VerificationDenyTape (history pair)
open VerificationSigningPacket (dest reply next)
open VerificationSigningGate (allowed mark)
abbrev State := Cursor × Signed
def enc (s : State) := MultiTapeTM.frame (wire s.1)++history s.2
def left : Cursor → ℕ
  | .live i => i
  | .closed _ => 0
structure Inv (T L N : ℕ) (s : State) : Prop where
  count : left s.1+s.2.length≤N
  saved : (wire s.1).length≤T+N+1
  widths : ∀ z∈s.2,z.1.length≤T ∧ z.2.length≤L

def B (T L : ℕ) := 2*(T+L)+3
def C (T L N : ℕ) := T+N+1+N*(4*(T+L)+5)
def D (T L N : ℕ) := 3*C T L N+1
theorem room {T L N : ℕ} {s : State} (h : Inv T L N s) :
    s.2.length≤N ∧ (∀ z∈s.2,(pair z).length<B T L) ∧
    (wire s.1).length≤C T L N ∧ (history s.2).length≤C T L N ∧ (enc s).length≤D T L N := by
  have count := h.count
  have w := h.saved
  have num : s.2.length≤N := by omega
  have bound := (MACChallengeIDLocalJournalCost.history_size s.2 T L h.widths).trans (Nat.mul_le_mul_right _ num)
  refine ⟨num,?_,by unfold C;omega,by unfold C;omega,?_⟩
  · intro z hz;have := h.widths z hz;simp [pair,PRFMAC.length_two,B];omega
  · simp only [enc,D,C,List.length_append,MultiTapeTM.length_frame];omega

def signNext (p : MAC.Params) (q t : W) (s : State) : State :=
  (VerificationCapture.step s.1 true q,if allowed p q s.1=[] then s.2 else (q,t)::s.2)
def verifyNext (q : W) (s : State) : State := (VerificationCapture.step s.1 false q,s.2)
theorem verify_inv {T L N : ℕ} (q : W) (s : State) (h : Inv T L N s) (hq : q.length≤T) :
    Inv T L N (verifyNext q s) := by
  obtain ⟨v,xs⟩ := s
  obtain ⟨count,sz,hw⟩ := h
  cases v with
  | closed => exact ⟨count,sz,hw⟩
  | live i =>
    cases i <;> refine ⟨?_,?_,hw⟩ <;> simp_all [verifyNext,VerificationCapture.step,wire,left] <;> omega

theorem sign_inv {T L N : ℕ} (p : MAC.Params) (q t : W) (s : State) (h : Inv T L N s)
    (hq : q.length≤T) (ht : t.length≤L) : Inv T L N (signNext p q t s) := by
  obtain ⟨v,xs⟩ := s
  obtain ⟨count,sz,hw⟩ := h
  cases v with
  | closed => exact ⟨count,sz,hw⟩
  | live i =>
    cases i with
    | zero => exact ⟨count,by simp [signNext,VerificationCapture.step,wire],hw⟩
    | succ i =>
      by_cases ok : q.length∈p.msgLens <;>
        simp only [signNext,allowed,mark,ok,ite_true,ite_false,List.cons_ne_nil,↓reduceIte,VerificationCapture.step]
      all_goals refine ⟨?_,?_,?_⟩
      all_goals simp_all [wire,left,List.mem_cons] <;> first | omega | grind

theorem initial (T L N : ℕ) : Inv T L N (.live N,[]) := by
  constructor <;> simp [left,wire] <;> omega
theorem log_next (p : MAC.Params) (q t : W) (s : State) :
    next p q t (history s.2) s.1=history (signNext p q t s).2 := by
  unfold next signNext
  split <;> simp [*,history,SigabaNeo.Tape.Prog.encodeTuple_cons]
end Foundations.VerificationSelectorState

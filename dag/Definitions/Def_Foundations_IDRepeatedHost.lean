import Definitions.Def_Foundations_IDTranscript
import Definitions.Def_Foundations_InlineRelay
import Definitions.Def_Foundations_SigmaBitGuess
/-! # Concurrent verifier slots in native identification
Boneh–Shoup, Attack Game 19.1 and Lemma 19.6, pp. 763–764. The four channels
request a transcript, start impersonation, open a slot, or finish a slot. For
the last two channels the payload is a pair (unary slot number, local request).
Each slot is the ordinary one-attempt ID verifier, so its only local handle is
zero. Slots can be opened and finished in any order. The slot labels are public. -/
namespace Foundations.IDRepeatedHost
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Store (r : ℕ) := Fin r → ID.GameState
abbrev State (r : ℕ) := Bool × Store r
abbrev Split (r : ℕ) := Bool × Store r × ID.GameState
def beginSlot (s : ID.GameState) := {s with impersonating := true}
def initial (r : ℕ) : State r := (false,fun _ => {})
def mark {r : ℕ} (j : Fin r) (s : State r) : Split r :=
  (s.1,Function.update s.2 j {},s.2 j)
noncomputable def readSlot {r : ℕ} (w : W) : Option (Fin r × W) := do
  let [iw,msg] ← decodeArgs 2 w | none
  let n ← ID.decodeIndex iw
  if h : n<r then some (⟨n,h⟩,msg) else none
noncomputable def single (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ch : Fin 6) (msg : W) :=
  ID.oracle p I ID.Attack.eavesdropping vk sk (ch,msg)
noncomputable def host {r : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (q : Fin 4 × W) (s : State r) : PMF (W × State r) :=
  if q.1=0 then
    if s.1 then PMF.pure ([],s) else (IDTranscript.transcript p I vk sk).map (fun t => (t,s))
  else if q.1=1 then PMF.pure ([],true,fun i => beginSlot (s.2 i))
  else if s.1 then
    match readSlot (r:=r) q.2 with
    | none => PMF.pure ([],s)
    | some (i,msg) => (single p I vk sk (if q.1=2 then 4 else 5) msg (s.2 i)).map fun a =>
        (a.1,true,Function.update s.2 i a.2)
  else PMF.pure ([],s)

noncomputable def embedded {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (q : Fin 4 × W) (s : Split r) : PMF (W × Split r) :=
  if q.1=0 then
    if s.1 then PMF.pure ([],s) else
      (single p I vk sk 0 q.2 s.2.2).map (fun a => (a.1,false,s.2.1,a.2))
  else if q.1=1 then
    (single p I vk sk 3 q.2 s.2.2).map fun a =>
      (a.1,true,Function.update (fun i => beginSlot (s.2.1 i)) j {},a.2)
  else if s.1 then
    match readSlot (r:=r) q.2 with
    | none => PMF.pure ([],s)
    | some (i,msg) =>
      let ch : Fin 6 := if q.1=2 then 4 else 5
      if i=j then (single p I vk sk ch msg s.2.2).map fun a => (a.1,true,s.2.1,a.2)
      else (single p I vk sk ch msg (s.2.1 i)).map fun a =>
        (a.1,true,Function.update s.2.1 i a.2,s.2.2)
  else PMF.pure ([],s)

def Sync {r : ℕ} (s : State r) := ∀ i,(s.2 i).impersonating=s.1
private theorem local_phase (p : ID.Params) (I : Impl ID.sig) (vk sk w : W) (ch : Fin 6)
    (hch : ch=4 ∨ ch=5) (s : ID.GameState) (a : W × ID.GameState)
    (ha : a∈(single p I vk sk ch w s).support) : a.2.impersonating=s.impersonating := by
  rcases hch with rfl|rfl <;> simp only [single,ID.oracle] at ha
  all_goals
    repeat' first | split at ha | contradiction | simp_all only [PMF.mem_support_pure_iff,PMF.mem_support_map_iff]
    all_goals first | obtain ⟨_,_,rfl⟩ := ha;rfl | subst a;rfl | rfl

theorem invariant {r : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 4 × W)
    (s : State r) (hs : Sync s) (a : W × State r) (ha : a∈(host p I vk sk q s).support) : Sync a.2 := by
  unfold host at ha
  split at ha
  · split at ha
    · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
    · rw [PMF.mem_support_map_iff] at ha;obtain ⟨_,_,rfl⟩ := ha;exact hs
  · split at ha
    · rw [PMF.mem_support_pure_iff] at ha;subst a;intro i;rfl
    · split at ha
      next active =>
        split at ha
        · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
        next i msg he =>
          rw [PMF.mem_support_map_iff] at ha
          obtain ⟨v,hv,rfl⟩ := ha
          intro k
          by_cases e : k=i
          · subst k
            simpa [Function.update_self,← active] using (local_phase p I vk sk msg _ (by split <;> simp) _ _ hv).trans (hs i)
          · simpa [Function.update_of_ne e,← active] using hs k
      · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
end Foundations.IDRepeatedHost

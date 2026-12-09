import Definitions.Def_Foundations_OAEPRightExposure

/-! Recover candidate seeds from both journals, including checksum queries
with the message suffix. The cardinality bound counts each query once. -/
namespace Foundations.OAEPJournalExposure
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPChallengeReadHit
open OAEPRightExposure
open scoped ENNReal

def parse (plus : Bool) (m x : Word) : Word :=
  if plus then if x[1]?=some true then (x.drop 2).take (x.length-2-m.length) else x.drop 2
  else x.drop 1

def candidates (plus : Bool) (m : Word) (s : ROM.State) :=
  ((s.publicLog++s.schemeLog).map (parse plus m)).toFinset

def keys (plus : Bool) (m r : Word) : Set Word :=
  if plus then {false::false::r,false::true::(r++m)} else {false::r}

theorem covers (plus : Bool) (m r : Word) (s : ROM.State) (h : hit (keys plus m r) s) :
    r∈candidates plus m s := by
  obtain ⟨x,hx,log⟩ := h
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨x,List.mem_append.mpr log,?_⟩
  cases plus with
  | false => change x=false::r at hx;subst x;rfl
  | true =>
    change x=false::false::r ∨ x=false::true::(r++m) at hx
    rcases hx with rfl|rfl
    · rfl
    · change (r++m).take ((false::true::(r++m)).length-2-m.length)=r
      rw [show (false::true::(r++m)).length-2-m.length=r.length by simp]
      simp

theorem count (plus : Bool) (m : Word) (s : ROM.State) :
    (candidates plus m s).card ≤ s.publicLog.length+s.schemeLog.length := by
  simpa [candidates] using List.toFinset_card_le ((s.publicLog++s.schemeLog).map (parse plus m))

noncomputable def joint {α : Type} (plus : Bool) (p : Params) (h z : ℕ) (msg : Word)
    (s : ROM.State) (next : Word → Script α) :=
  ∑' v,uniformWord z v * ∑' t,uniformWord h t * ∑' raw,uniformWord p.outLen raw *
    (run p (OAEPRightExposure.install s (right plus v) raw) (next (blocks plus h z t v))).toOuterMeasure
      {y | seed h t raw∈candidates plus msg y.2 ∧ hit {right plus v} y.2}

def Budget {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (s : ROM.State)
    (next : Word → Script α) :=
  ∀ t v y,y∈(run p s (next (blocks plus h z t v))).support →
    y.2.publicLog.length+y.2.schemeLog.length≤Q

theorem compare {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (m : Word)
    (s : ROM.State) (next : Word → Script α) (cap : h≤p.outLen) (hq : Budget plus p h z Q s next) :
    OAEPRetainedChallenge.risk plus p h z s next (keys plus m) ≤
    joint plus p h z m s next + Q*(1/2^h:ℝ≥0∞) :=
  challenge plus p h z Q cap s next _ (fun _ _ y => candidates plus m y.2)
    (fun r _ _ y => covers plus m r y.2) (fun t v y hy => (count plus m y.2).trans (hq t v y hy))

theorem guarded {α : Type} (h z Q : ℕ) (d : Word) (hd : d.length=z) (s : ROM.State)
    (next : Word → Script α) (hq : Budget false (OAEPMaskingROM.params h z) h z Q s next) :
    let p := OAEPMaskingROM.params h z
    CloseTo ((uniformWord h).bind fun r => (OAEPMaskingROM.pad h z r d s).bind
      fun a => (lazyRun p (next (OAEPData.word h z a.1)) a.2).map Prod.fst)
      (OAEPRetainedChallenge.ideal false p h z s next)
      ((s.table.length*(1/2^h:ℝ≥0∞)+s.table.length*(1/2^z:ℝ≥0∞))+
        (joint false p h z d s next + Q*(1/2^h:ℝ≥0∞))) := by
  intro p
  exact (OAEPRetainedChallenge.guarded h z d hd s next).mono
    (add_le_add_right (compare false p h z Q d s next (le_max_left ..) hq) _)

theorem plus {α : Type} (w : OAEPPlusROM.Widths) (Q : ℕ) (m : Word) (hm : m.length=w.msg)
    (s : ROM.State) (next : Word → Script α)
    (hq : Budget true (OAEPPlusROM.params w) w.seed (w.msg+w.tag) Q s next) :
    let p := OAEPPlusROM.params w
    let n := w.msg+w.tag
    CloseTo ((uniformWord w.seed).bind fun r => (OAEPPlusROM.pad w m r s).bind
      fun a => (lazyRun p (next a.1) a.2).map Prod.fst)
      (OAEPRetainedChallenge.ideal true p w.seed n s next)
      ((s.table.length*(1/2^w.seed:ℝ≥0∞)+s.table.length*(1/2^n:ℝ≥0∞))+
        (joint true p w.seed n m s next + Q*(1/2^w.seed:ℝ≥0∞))) := by
  intro p n
  exact (OAEPRetainedChallenge.plus w m hm s next).mono
    (add_le_add_right (compare true p w.seed n Q m s next (by dsimp [p,OAEPPlusROM.params];omega) hq) _)
end Foundations.OAEPJournalExposure

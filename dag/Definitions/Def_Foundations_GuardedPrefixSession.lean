import Definitions.Def_Foundations_GuardedPrefixTransition
import Definitions.Def_Foundations_RandomPrefixGuard

/-! # Adaptive guarded-prefix games with native history detection and routing
Both fallback experiments consume the history returned by the tape router.
They stop before the first conflicting host query, for any answering table. -/
namespace Foundations.GuardedPrefixSession
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing EncodedPRF GuardedPrefixTape
private theorem no_pair : decodeArgs 2 []=none := by
  cases h : decodeArgs 2 [] with
  | none => rfl
  | some xs =>
    have e := EtM.decodeArgs_some h
    cases xs with
    | nil => simp at e
    | cons x xs => simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at e
open GuardedPrefixHistory (history bit bad)
open MaskedLastPrefix (related)

def cap (B Q : ℕ) := B+Q*(4*B+2)+1
def pairs {B : ℕ} (e : Relay.WordLe B → W) (s : List (Relay.WordLe B)) := s.map (fun x => (x.val,e x))
theorem logsize {B : ℕ} (e : Relay.WordLe B → W) (width : ∀ x,(e x).length≤B) (s : List (Relay.WordLe B)) :
    (history (pairs e s)).length ≤ s.length*(4*B+2) := by
  induction s with
  | nil => simp [history,pairs,GuardedPrefixHistory.words,encodeTuple_nil]
  | cons z s ih =>
    have eq : history (pairs e (z::s))=MultiTapeTM.frame z.val++MultiTapeTM.frame (e z)++history (pairs e s) := by
      simp [history,pairs,GuardedPrefixHistory.words,encodeTuple_cons]
    rw [eq,List.length_append,List.length_append,MultiTapeTM.length_frame,MultiTapeTM.length_frame,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    have := z.property
    have := width z
    omega

noncomputable def session {B : ℕ} {Y : Type} (e : Relay.WordLe B → W) (g : W → Y) (b : Bool) (Q : ℕ) :
    Tree (Relay.WordLe B) Y → W → PMF (Bool × List W)
  | .pure a,_ => PMF.pure (a,[])
  | .liftBind q k,log => do
    let C := cap B Q
    let verdict ← (GuardedPrefixMachine.machine (B+1) Q C).run (encodeTuple [q.val,e q,log])
    let packet ← (GuardedPrefixTransition.machine C).run (encodeTuple [[false],verdict,q.val,e q,log])
    match decodeArgs 2 packet with
    | some [dest,next] => (session e g b Q (k (g dest)) next).map fun z => (z.1,dest::z.2)
    | _ => PMF.pure (b,[])

theorem exact_game {B : ℕ} {Y : Type} (e : Relay.WordLe B → W) (width : ∀ x,(e x).length≤B)
    (g : W → Y) (b : Bool) (Q : ℕ) (a : Tree (Relay.WordLe B) Y) (s : List (Relay.WordLe B))
    (limit : s.length+(transcript (g ∘ e) a).2.length≤Q) :
    session e g b Q a (history (pairs e s)) =
      PMF.pure (transcript g (RandomPrefixGuard.guardQuery related e b s a)) := by
  classical
  induction a generalizing s with
  | pure v => rfl
  | liftBind q k ih =>
    have count : s.length+((transcript (g ∘ e) (k (g (e q)))).2.length+1)≤Q := limit
    have hq := q.property
    have he := width q
    have big : B≤cap B Q := by unfold cap;omega
    have hs : s.length≤Q := by omega
    have sz := (logsize e width s).trans (Nat.mul_le_mul_right _ hs)
    have hl : (history (pairs e s)).length≤cap B Q := by unfold cap;omega
    have equiv : bad q.val (e q) (pairs e s) ↔ ∃ z∈s,q≠z ∧ related (e q) (e z) := by
      simp [bad,pairs,Subtype.ext_iff]
    rw [session]
    simp only [Bind.bind]
    rw [GuardedPrefixMachine.law (B+1) Q (cap B Q) q.val (e q) (pairs e s) (hq.trans big) (he.trans big) hl
      (by simpa [pairs] using hs) (by
        intro z hz;obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨Nat.lt_succ_of_le a.property,Nat.lt_succ_of_le (width a)⟩),PMF.pure_bind,
      (GuardedPrefixTransition.law (cap B Q) false q.val (e q) (pairs e s) (hq.trans big) (he.trans big) hl).2,PMF.pure_bind]
    rw [RandomPrefixGuard.guardQuery]
    by_cases conflict : ∃ z∈s,q≠z ∧ related (e q) (e z)
    · simp only [bit,decide_eq_true (equiv.mpr conflict),Bool.false_or,ite_true,conflict,↓reduceIte,no_pair];rfl
    · simp only [bit,decide_eq_false (mt equiv.mp conflict),Bool.false_or,Bool.false_eq_true,ite_false,conflict,
        show decodeArgs 2 (encodeTuple [e q,history ((q.val,e q)::pairs e s)])=_ from CPACipher.decodeArgs_encodeTuple [e q,history ((q.val,e q)::pairs e s)]]
      rw [show (q.val,e q)::pairs e s=pairs e (q::s) from rfl,ih _ (q::s) (by simp only [List.length_cons];omega),PMF.pure_map]
      rfl
end Foundations.GuardedPrefixSession

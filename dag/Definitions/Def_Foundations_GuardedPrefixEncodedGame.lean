import Definitions.Def_Foundations_GuardedPrefixEncoder
import Definitions.Def_Foundations_GuardedPrefixSession
import Definitions.Def_Foundations_RandomPrefixGuard

/-! # Adaptive guarded-prefix games with native history detection and routing
Both fallback experiments consume the history returned by the tape router.
They stop before the first conflicting host query, for any answering table. -/
namespace Foundations.GuardedPrefixEncodedGame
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

open GuardedPrefixSession (pairs cap logsize)
noncomputable def session {B : ℕ} {Y : Type} (E : Machine) (g : W → Y) (b : Bool) (Q : ℕ) :
    Tree (Relay.WordLe B) Y → W → PMF (Bool × List W)
  | .pure a,_ => PMF.pure (a,[])
  | .liftBind q k,log => do
    let C := cap B Q
    let packet ← (GuardedPrefixEncoder.machine (B+1) Q C E).run (encodeTuple [[false],q.val,log])
    match decodeArgs 2 packet with
    | some [dest,next] => (session (B:=B) E g b Q (k (g dest)) next).map fun z => (z.1,dest::z.2)
    | _ => PMF.pure (b,[])

theorem exact_game {B : ℕ} {Y : Type} (e : Relay.WordLe B → W) (width : ∀ x,(e x).length≤B)
    (E : Machine) (enc : ∀ q : Relay.WordLe B,E.run q.val=PMF.pure (e q))
    (g : W → Y) (b : Bool) (Q : ℕ) (a : Tree (Relay.WordLe B) Y) (s : List (Relay.WordLe B))
    (limit : s.length+(transcript (g ∘ e) a).2.length≤Q) :
    session (B:=B) E g b Q a (history (pairs e s)) =
      PMF.pure (transcript g (RandomPrefixGuard.guardQuery related e b s a)) := by
  classical
  induction a generalizing s with
  | pure v => rfl
  | liftBind q k ih =>
    have count : s.length+((transcript (g ∘ e) (k (g (e q)))).2.length+1)≤Q := limit
    have hq := q.property
    have he := width q
    have big : B≤cap B Q := by unfold GuardedPrefixSession.cap;omega
    have hs : s.length≤Q := by omega
    have sz := (logsize e width s).trans (Nat.mul_le_mul_right _ hs)
    have hl : (history (pairs e s)).length≤cap B Q := by unfold GuardedPrefixSession.cap;omega
    have equiv : bad q.val (e q) (pairs e s) ↔ ∃ z∈s,q≠z ∧ related (e q) (e z) := by
      simp [bad,pairs,Subtype.ext_iff]
    rw [session]
    simp only [Bind.bind]
    rw [GuardedPrefixEncoder.law (B+1) Q (cap B Q) E false q.val (e q) (pairs e s) (enc q) (hq.trans big) (he.trans big) hl
      (by simpa [pairs] using hs) (by
        intro z hz;obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨Nat.lt_succ_of_le a.property,Nat.lt_succ_of_le (width a)⟩),PMF.pure_bind]
    rw [RandomPrefixGuard.guardQuery]
    by_cases conflict : ∃ z∈s,q≠z ∧ related (e q) (e z)
    · simp only [bit,decide_eq_true (equiv.mpr conflict),Bool.false_or,ite_true,conflict,↓reduceIte,no_pair];rfl
    · simp only [bit,decide_eq_false (mt equiv.mp conflict),Bool.false_or,Bool.false_eq_true,ite_false,conflict,
        show decodeArgs 2 (encodeTuple [e q,history ((q.val,e q)::pairs e s)])=_ from CPACipher.decodeArgs_encodeTuple [e q,history ((q.val,e q)::pairs e s)]]
      rw [show (q.val,e q)::pairs e s=pairs e (q::s) from rfl,ih _ (q::s) (by simp only [List.length_cons];omega),PMF.pure_map]
      rfl
end Foundations.GuardedPrefixEncodedGame

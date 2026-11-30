import Definitions.Def_Foundations_SigChallengeIDRequestPacket
import Definitions.Def_Foundations_SigChallengeIDVerifierRetirePort

/-! # Dispatch a two-field request to its table in the complete session packet

The prover path closes a live prover only before impersonation. The verifier
path returns the full pre-close verifier row. Both paths carry the submitted
second field to the primitive-call continuation, even when that field is empty.
-/
namespace Foundations.SigChallengeIDPacketRetirement
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer staged word)
open SigChallengeIDVerifierJournal (Row journal)
open SigChallengeIDSlotOpening (bits)
abbrev Half := Store 12

def lo (i : Fin 12) : Fin 24 := ⟨i.val,by omega⟩
def hi (i : Fin 12) : Fin 24 := ⟨12+i.val,by omega⟩
def halves (a b : Half) (i : Fin 24) : W :=
  if h : i.val<12 then a ⟨i.val,h⟩ else b ⟨i.val-12,by omega⟩

theorem left (P : Prog 12) (a b : Half) :
    (P.map lo).run (halves a b)=halves (P.run a) b := by
  have inj : Function.Injective lo := fun _ _ h => Fin.ext (congrArg (fun i : Fin 24 => i.val) h)
  have eq : halves a b ∘ lo=a := by funext i;simp [halves,lo,i.isLt,Function.comp_apply]
  rw [run_map inj,eq]
  funext i
  by_cases h : i.val<12
  · let j : Fin 12 := ⟨i.val,h⟩
    rw [show i=lo j from rfl,inj.extend_apply];simp [halves,lo,j.isLt]
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨j,rfl⟩;exact h j.isLt)]
    simp [halves,h]

theorem right (P : Prog 12) (a b : Half) :
    (P.map hi).run (halves a b)=halves a (P.run b) := by
  have inj : Function.Injective hi := by intro i j e;have h := congrArg Fin.val e;apply Fin.ext;dsimp [hi] at h;omega
  have eq : halves a b ∘ hi=b := by funext i;simp [halves,hi,Function.comp_apply]
  rw [run_map inj,eq]
  funext i
  by_cases h : i.val<12
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨j,rfl⟩;dsimp [hi] at h;omega)]
    simp [halves,h]
  · let j : Fin 12 := ⟨i.val-12,by omega⟩
    rw [show i=hi j from Fin.ext (by dsimp [hi,j];omega),inj.extend_apply];simp [halves,hi]

def prep (B : ℕ) : Prog 24 :=
  .prim (.copy 12 0) ⨾ (SigChallengeIDJournalFrame.unpack B).map lo ⨾ (SigChallengeIDRequestPacket.program B).map hi

abbrev zero : Half := fun _ => []
def initial (q st : W) := halves (outer q [] st) zero

noncomputable def fields (q : W) : Half := match decodeArgs 2 q with
  | some [i,z] => SigChallengeIDRequestPacket.stage q [] i z true
  | _ => SigChallengeIDRequestPacket.stage q [] [] [] false

theorem prep_run (B : ℕ) (q vk saved rows live : W) (p t : Bool)
    (hq : q.length≤B) (hv : vk.length≤B) (hs : saved.length≤B) (hj : rows.length+1≤B) :
    (prep B).run (initial q (word p t vk saved rows live))=
    halves (staged q [] p t vk saved rows live) (fields q) := by
  have cp (w : W) : (Prim.copy 12 0).apply (initial q w)=halves (outer q [] w) (outer q [] []) := by
    funext i;fin_cases i <;> rfl
  rw [prep,run_seq,run_prim,cp,run_seq,left,SigChallengeIDJournalFrame.unpack_run _ _ _ _ _ _ _ _ hv hs hj,right,SigChallengeIDRequestPacket.law _ _ _ hq]
  cases e : decodeArgs 2 q with
  | none => simp [fields,e]
  | some xs => rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simp [fields,e]

def select (ver : Bool) := if ver then (2 : Fin 24) else 10
def takeP (ver : Bool) : Prog 24 :=
  .prim (.copy 9 17) ⨾ .prim (.copy 12 16) ⨾ .prim (.copy 14 (select ver)) ⨾
  .prim (.clear 16) ⨾ .prim (.clear 17) ⨾ .prim (.clear 18)
def returnP (ver : Bool) : Prog 24 :=
  .prim (.copy (select ver) 14) ⨾ .prim (.copy 1 13) ⨾ .prim (.copy 17 9) ⨾
  .prim (.clear 9) ⨾ .prim (.clear 12) ⨾ .prim (.clear 13) ⨾ .prim (.clear 14)
def reject : Prog 24 :=
  .prim (.clear 12) ⨾ .prim (.clear 16) ⨾ .prim (.clear 17) ⨾ .prim (.clear 18)
def closeP (ver : Bool) (n B : ℕ) : Prog 12 :=
  if ver then SigChallengeIDVerifierRetire.program n B else
    (SigChallengeIDSlotClosing.program B).map SigChallengeIDJournalAllocate.emb
def branch (ver : Bool) (n B : ℕ) := takeP ver ⨾ (closeP ver n B).map hi ⨾ returnP ver
def gate (ver : Bool) (n B : ℕ) : Prog 24 :=
  .ifBit 18 (if ver then branch true n B else .ifBit 11 reject (branch false n B)) reject
def dispatch (ver : Bool) (n B : ℕ) :=
  prep B ⨾ gate ver n B ⨾ (SigChallengeIDJournalFrame.put B).map lo

def spare (z : W) : Half := Function.update zero 5 z

theorem branch_run (ver : Bool) (n B : ℕ) (q i z vk saved rows live ans next : W) (p t : Bool)
    (eq : (closeP ver n B).run (outer i [] (if ver then rows else live))=outer i ans next) :
    (branch ver n B).run (halves (staged q [] p t vk saved rows live)
      (SigChallengeIDRequestPacket.stage q [] i z true))=
    halves (staged q ans p t vk saved (if ver then next else rows) (if ver then live else next)) (spare z) := by
  let a := staged q [] p t vk saved rows live
  have cp : (takeP ver).run (halves a (SigChallengeIDRequestPacket.stage q [] i z true))=
      halves (Function.update a 9 z) (outer i [] (if ver then rows else live)) := by
    cases ver <;> funext j <;> fin_cases j <;> rfl
  rw [branch,run_seq,cp,run_seq,right,eq]
  cases ver <;> funext j <;> fin_cases j <;> rfl

theorem reject_run (q i z vk saved rows live : W) (p t ok : Bool) :
    reject.run (halves (staged q [] p t vk saved rows live) (SigChallengeIDRequestPacket.stage q [] i z ok))=
      halves (staged q [] p t vk saved rows live) (spare []) := by
  funext j;fin_cases j <;> rfl

theorem prover_close (B n : ℕ) (idx : W) (xs : List (Option W)) (hi' : idx.length≤B) (hx : xs.length≤B) :
    (closeP false n B).run (outer idx [] (bits xs))=
      outer idx (SigChallengeIDSlotInvariant.transition xs idx).1 (bits (SigChallengeIDSlotInvariant.transition xs idx).2) := by
  apply SigChallengeIDSharedOpenPorts.lift_run
  rw [SigChallengeIDSlotClosing.law _ _ _ hi' (by simpa [bits] using hx),SigChallengeIDSlotInvariant.agrees]

theorem verifier_close (B n : ℕ) (idx : W) (xs : List Row) (hi' : idx.length≤B)
    (good : SigChallengeIDVerifierRetire.good n xs) (hx : (journal xs).length≤B) :
    (closeP true n B).run (outer idx [] (journal xs))=
      outer idx (SigChallengeIDVerifierRetirePort.transition xs idx).1 (journal (SigChallengeIDVerifierRetirePort.transition xs idx).2) :=
  SigChallengeIDVerifierRetirePort.exact_run n B idx xs good hi' hx

end Foundations.SigChallengeIDPacketRetirement

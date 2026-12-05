import Definitions.Def_Foundations_SigChallengeIDDispatchSemantics

/-! # Persisting the first accepted verifier attempt in the session packet
The candidate is the two-field primitive forgery. Its encoding is nonempty
also when both fields are empty, so a blank field represents absence exactly.
-/
namespace Foundations.SigChallengeIDFirstWitnessTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (staged outer word)
open SigChallengeIDPacketRetirement (halves lo left zero)
open MultiTapeTM (frame)

def savedWord : Option (W × W) → W
  | none => []
  | some (c,z) => encodeTuple [c,z]

def retain (old : Option (W × W)) (attempt accepted : Bool) (c z : W) :=
  if attempt && accepted && old.isNone then some (c,z) else old

def extra (c z : W) (attempt accepted : Bool) : SigChallengeIDPacketRetirement.Half :=
  ld [0,1,2,3] [frame c,z,[attempt],[accepted]]

def saveP (B : ℕ) : Prog 24 := .prim (.copy 8 12) ⨾ .prim (.copy 16 13) ⨾ frmN 8 16 B
def chooseP (B : ℕ) : Prog 24 :=
  .ifBit 14 (.ifBit 15 (.ifBlank 8 (saveP B) (Prog.nop 1)) (Prog.nop 1)) (Prog.nop 1)

theorem write (B : ℕ) (q vk rows live c z : W) (p t attempt accepted : Bool) (hz : z.length≤B) :
    (saveP B).run (halves (staged q [] p t vk [] rows live) (extra c z attempt accepted))=
      halves (staged q [] p t vk (savedWord (some (c,z))) rows live) (extra c z attempt accepted) := by
  simp only [saveP,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=8) (a:=16) (by decide) _ _ (by exact hz)]
  funext i;fin_cases i <;> simp [halves,staged,extra,savedWord,ld,updApp,encodeTuple_cons,encodeTuple_nil]

theorem choose (B : ℕ) (q vk rows live c z : W) (old : Option (W × W)) (p t attempt accepted : Bool) (hz : z.length≤B) :
    (chooseP B).run (halves (staged q [] p t vk (savedWord old) rows live) (extra c z attempt accepted))=
      halves (staged q [] p t vk (savedWord (retain old attempt accepted c z)) rows live) (extra c z attempt accepted) := by
  cases attempt <;> cases accepted <;> cases old with
  | none =>
    first
    | solve | simp [chooseP,run_ifBit,run_ifBlank,halves,staged,extra,ld,updApp,hd,savedWord,retain,run_nop]
    | change (saveP B).run _=_
      exact write B q vk rows live c z p t true true hz
  | some pair =>
    obtain ⟨m,s⟩ := pair
    simp [chooseP,run_ifBit,run_ifBlank,halves,staged,extra,ld,updApp,hd,savedWord,encodeTuple_cons,encodeTuple_nil,
      retain,run_nop]

def program (B : ℕ) : Prog 24 :=
  (SigChallengeIDJournalFrame.unpack B).map lo ⨾ chooseP B ⨾ (SigChallengeIDJournalFrame.put B).map lo ⨾
    .prim (.copy 1 15) ⨾ .prim (.clear 12) ⨾ .prim (.clear 13) ⨾ .prim (.clear 14) ⨾ .prim (.clear 15)

theorem law (B : ℕ) (q vk rows live c z : W) (old : Option (W × W)) (p t attempt accepted : Bool)
    (hv : vk.length≤B) (hs : (savedWord old).length≤B) (hj : rows.length+1≤B) (hl : live.length≤B)
    (hp : (encodeTuple [c,z]).length≤B) :
    (program B).run (halves (outer q [] (word p t vk (savedWord old) rows live)) (extra c z attempt accepted))=
      halves (outer q (encBit accepted) (word p t vk (savedWord (retain old attempt accepted c z)) rows live)) zero := by
  have hz : z.length≤B := by rw [PRFMAC.length_two] at hp;omega
  have hs' : (savedWord (retain old attempt accepted c z)).length≤B := by
    unfold retain;split
    · exact hp
    · exact hs
  rw [program,run_seq,left,SigChallengeIDJournalFrame.unpack_run _ _ _ _ _ _ _ _ hv hs hj,run_seq,choose _ _ _ _ _ _ _ _ _ _ _ _ hz,
    run_seq,left,SigChallengeIDJournalFrame.put_run _ _ _ _ _ _ _ _ _ hv hs' hj hl]
  funext i;fin_cases i <;> rfl

end Foundations.SigChallengeIDFirstWitnessTape

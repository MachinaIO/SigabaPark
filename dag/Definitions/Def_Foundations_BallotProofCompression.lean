import Definitions.Def_Foundations_FiatShamirROMVoteBits

/-! Compact encrypted-bit ballots in §20.3.1 retain both challenge shares and
both responses. Their four group commitments are determined by these values. -/
namespace Foundations.BallotProofCompression
open Cslib ElGamalStatementSigma Crypto.Protocols.SigmaProtocol
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
abbrev Ticket (C : Type) (q : ℕ) := C × C × ZMod q × ZMod q
abbrev First (G : Type) := (G × G) × (G × G)
def branch (g : G) (y : Cipher G) (c z : ZMod q) : G × G :=
  (z • g,z • y.1) - c • y.2
def rebuild (g : G) (ι : C ↪ ZMod q) (y : Cipher G) (u : Ticket C q) : First G :=
  (branch g y (ι u.1) u.2.2.1,branch g (choices g y).2 (ι u.2.1) u.2.2.2)
def compact (c : C) (z : C × ZMod q × ZMod q) : Ticket C q := (z.1,c-z.1,z.2)
def reply (u : Ticket C q) := (u.1,u.2.2)
def accepts (g : G) (ι : C ↪ ZMod q) (H : Cipher G → First G → C) (y : Cipher G) (u : Ticket C q) :=
  H y (rebuild g ι y u)=u.1+u.2.1

theorem reconstruct (g : G) (ι : C ↪ ZMod q) (y : Cipher G) (t : First G)
    (c : C) (z : C × ZMod q × ZMod q) :
    (bitP g ι).accept (choices g y) t c z ↔ rebuild g ι y (compact c z)=t := by
  change (decide (_ = _) = true ∧ decide (_ = _) = true) ↔ _
  simp only [decide_eq_true_eq]
  rcases t with ⟨a,b⟩
  change ((z.2.1 • g,z.2.1 • y.1) = a+ι z.1 • y.2 ∧
    (z.2.2 • g,z.2.2 • y.1)=b+ι (c-z.1) • (choices g y).2.2) ↔ _
  simp only [rebuild,compact,branch,Prod.mk.injEq,sub_eq_iff_eq_add]
  rfl

theorem expanded (g : G) (ι : C ↪ ZMod q) (H : Cipher G → First G → C)
    (y : Cipher G) (u : Ticket C q) : accepts g ι H y u ↔
    ∃ t c, (bitP g ι).accept (choices g y) t c (reply u) ∧ H y t=c ∧ compact c (reply u)=u := by
  constructor
  · intro h
    refine ⟨rebuild g ι y u,u.1+u.2.1,?_,h,?_⟩
    · apply (reconstruct ..).mpr
      simp [compact,reply]
    · simp [compact,reply]
  · rintro ⟨t,c,ok,hh,back⟩
    have rt := (reconstruct ..).mp ok
    rw [back] at rt
    have eq := congrArg (fun v : Ticket C q => v.1+v.2.1) back
    unfold accepts
    rw [rt,hh,←eq];simp [compact]

end Foundations.BallotProofCompression

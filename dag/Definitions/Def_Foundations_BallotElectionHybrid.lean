import Definitions.Def_Foundations_BallotDDHPrivacy

/-! All voters use the same public key and programmable oracle. A single DDH
trial generates the other voters' proofs and presents the whole bulletin board
and final oracle cache to the given observer. -/
namespace Foundations.BallotElectionHybrid
open Cslib Probability Probability.PMF BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open scoped ENNReal
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
abbrev Board (G C : Type) (q : ℕ) := List (Cipher G × Ticket C q) × Log G C
abbrev Observe (G C : Type) (q : ℕ) := G → Board G C q → PMF Bool
def post (s : Board G C q) (y : Cipher G) (p : Ticket C q × Log G C) : Board G C q :=
  ((y,p.1)::s.1,p.2)

noncomputable def vote (g : G) (ι : C ↪ ZMod q) (pk : G) (b : Bool) (s : Board G C q) :=
  (uniformOfFintype (ZMod q)).bind fun r =>
    (BallotOraclePrivacy.real g ι pk r b s.2).map (post s (encrypt g pk r b))
noncomputable def election (g : G) (ι : C ↪ ZMod q) (pk : G) : List Bool → Board G C q → PMF (Board G C q)
  | [],s => PMF.pure s
  | b::bs,s => (vote g ι pk b s).bind (election g ι pk bs)

theorem append (g : G) (ι : C ↪ ZMod q) (pk : G) (bs cs : List Bool) (s : Board G C q) :
    election g ι pk (bs++cs) s=(election g ι pk bs s).bind (election g ι pk cs) := by
  induction bs generalizing s with
  | nil => simp [election]
  | cons b ls ih =>
    simp only [List.cons_append,election,PMF.bind_bind]
    apply congrArg (PMF.bind _);funext u;exact ih u

private theorem growth (g : G) (ι : C ↪ ZMod q) (pk : G) (bs : List Bool) (s t : Board G C q)
    (h : t∈(election g ι pk bs s).support) : t.2.length≤s.2.length+bs.length := by
  induction bs generalizing s with
  | nil => have eq : t=s := (PMF.mem_support_pure_iff ..).mp h;subst t;simp
  | cons b bs ih =>
    obtain ⟨u,hu,ht⟩ := (PMF.mem_support_bind_iff ..).mp h
    have bound := ih u ht
    obtain ⟨r,_,p,hp,rfl⟩ := by simpa only [vote,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] using hu
    have add : p.2.length≤s.2.length+1 := by
      simp only [BallotOraclePrivacy.real,PMF.mem_support_bind_iff] at hp
      obtain ⟨row,_,hp⟩ := hp
      split at hp
      · rw [PMF.mem_support_pure_iff] at hp;subst p;simp
      · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hp;simp [output]
    simp only [post,List.length_cons] at bound ⊢
    omega

noncomputable def game (g : G) (ι : C ↪ ZMod q) (s : Board G C q) (A : Observe G C q) (bs : List Bool) :=
  (uniformOfFintype (ZMod q)).bind fun a => (election g ι (a • g) bs s).bind (A (a • g))

noncomputable def test (g : G) (ι : C ↪ ZMod q) (s : Board G C q) (A : Observe G C q)
    (pre suf : List Bool) (b : Bool) (pk u v : G) :=
  (election g ι pk pre s).bind fun t =>
    let y : Cipher G := (pk,u,v+if b then g else 0)
    (simulated g ι y t.2).bind fun p => (election g ι pk suf (post t y p)).bind (A pk)

theorem random_same (g : G) (ι : C ↪ ZMod q) (s : Board G C q) (A : Observe G C q)
    (pre suf : List Bool) (b : Bool) :
    BallotDDHPrivacy.random q g (test g ι s A pre suf b)=
      BallotDDHPrivacy.random q g (test g ι s A pre suf false) := by
  cases b with
  | false => rfl
  | true =>
    unfold BallotDDHPrivacy.random
    apply congrArg (PMF.bind _);funext a
    apply congrArg (PMF.bind _);funext r
    conv_rhs => rw [←uniformOfFintype_map_equiv (Equiv.addRight g),PMF.bind_map]
    apply congrArg (PMF.bind _);funext z
    simp [Function.comp_def,test]

theorem pivot (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (s : Board G C q) (A : Observe G C q) (pre suf : List Bool) (b : Bool) :
    CloseTo (game g ι s A (pre++b::suf))
      (BallotDDHPrivacy.dh (q:=q) g (test g ι s A pre suf b))
      ((s.2.length+pre.length : ℕ)*(q : ℝ≥0∞)⁻¹) := by
  apply CloseTo.bind_right
  intro a _
  rw [append,PMF.bind_bind]
  unfold test
  rw [PMF.bind_comm (uniformOfFintype (ZMod q)) (election g ι (a • g) pre s)]
  apply CloseTo.bind_right
  intro t ht
  simp only [election,vote,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply CloseTo.bind_right
  intro r _
  apply ((BallotOraclePrivacy.privacy g ι inj (a • g) r b t.2).bind_left _).mono
  gcongr
  exact_mod_cast growth g ι _ pre s t ht

theorem privacy (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (s : Board G C q) (A : Observe G C q) (xs ys : List Bool) (len : xs.length=ys.length) (ε : ℝ≥0∞)
    (ddh : ∀ pre suf b,pre.length+1+suf.length=xs.length →
      CloseTo (BallotDDHPrivacy.dh (q:=q) g (test g ι s A pre suf b))
        (BallotDDHPrivacy.random q g (test g ι s A pre suf b)) ε) :
    CloseTo (game g ι s A xs) (game g ι s A ys)
      (xs.length*(2*((s.2.length+xs.length : ℕ)*(q : ℝ≥0∞)⁻¹+ε))) := by
  let E := ((s.2.length+xs.length : ℕ) : ℝ≥0∞)*(q : ℝ≥0∞)⁻¹+ε
  have one (pre suf : List Bool) (b : Bool) (cap : pre.length+1+suf.length=xs.length) :
      CloseTo (game g ι s A (pre++b::suf)) (BallotDDHPrivacy.random q g (test g ι s A pre suf false)) E := by
    have h := (pivot g ι inj s A pre suf b).trans (ddh pre suf b cap)
    rw [random_same g ι s A pre suf b] at h
    apply h.mono
    unfold E;gcongr <;> omega
  have many (as bs pre : List Bool) (hs : as.length=bs.length) (cap : pre.length+as.length=xs.length) :
      CloseTo (game g ι s A (pre++as)) (game g ι s A (pre++bs)) (as.length*(2*E)) := by
    induction as generalizing bs pre with
    | nil =>
      obtain rfl : bs=[] := List.length_eq_zero_iff.mp hs.symm
      simp [CloseTo.refl]
    | cons b tail ih =>
      cases bs with
      | nil => simp at hs
      | cons c rest =>
        have lim : pre.length+1+tail.length=xs.length := by simp only [List.length_cons] at cap;omega
        have h := (one pre tail b lim).trans (one pre tail c lim).symm
        have ht : tail.length=rest.length := by simpa using hs
        have r := ih rest (pre++[c]) ht (by simp;omega)
        simp only [List.append_assoc,List.cons_append,List.nil_append] at r
        apply (h.trans r).mono
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,two_mul]
        apply le_of_eq;ac_rfl
  simpa [E] using many xs ys [] len (by simp)
end Foundations.BallotElectionHybrid

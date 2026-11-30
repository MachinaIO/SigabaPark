import Definitions.Def_Foundations_RSAFDHBranch
import Definitions.Def_Foundations_RSARevealExperiment

/-! # Programming both branches of randomized RSA-FDH

Boneh–Shoup Theorem 13.7. A signing request reveals only the unmarked
coordinate of the repeated-RSA table indexed by (message, bit). The attacker
receives exactly the selected root and bit. A fresh forgery on the other
branch gives an RSA root, also when the blinder has a nontrivial gcd with the
modulus. All public images used by the inverter are computable from the public
challenge. The root of the challenge is used only in the distribution proof. -/
namespace Foundations.RSAFDHPairedInverter
open RevealInversion RSARevealResidues RSAFDHBranch
variable {I : Type} [DecidableEq I] {n : ℕ} [NeZero n]
abbrev PairIndex (I : Type) := I × Bool
abbrev Forger (I : Type) (n : ℕ) := Strategy I (Bool × Z n) (Bool → Z n)

def mark (bits : I → Bool) (v : PairIndex I) := v.2 != bits v.1

def unpack (l : Transcript (I × Bool) (Z n)) : Transcript I (Bool × Z n) :=
  l.map (fun r => (r.1.1,r.1.2,r.2))

def adapt (A : Forger I n) (bits : I → Bool) : Strategy (I × Bool) (Z n) (Z n) :=
  fun ys l => match A (fun i b => ys (i,b)) (unpack l) with
  | .inl i => .inl (i,bits i)
  | .inr (i,b,x) => .inr ((i,b),x)

def pack (r : (I × (Bool × Z n)) × Transcript I (Bool × Z n)) :
    ((I × Bool) × Z n) × Transcript (I × Bool) (Z n) :=
  (((r.1.1,r.1.2.1),r.1.2.2), r.2.map fun a => ((a.1,a.2.1),a.2.2))

theorem adapt_run (A : Forger I n) (bits : I → Bool) (ys xs : I × Bool → Z n) :
    ∀ t (l : Transcript (I × Bool) (Z n)),
      run (adapt A bits) ys (fun j => some (xs j)) t l =
      (run A (fun i b => ys (i,b)) (fun i => some (bits i,xs (i,bits i))) t (unpack l)).map pack := by
  intro t
  induction t with
  | zero => simp [run]
  | succ t ih =>
    intro l
    cases choice : A (fun i b => ys (i,b)) (unpack l) with
    | inr r =>
      obtain ⟨i,b,v⟩ := r
      simp only [run,adapt,choice,Option.map_some]
      simp [pack,unpack,List.map_map,Function.comp_def]
    | inl i =>
      simp only [run,adapt,choice,Option.bind_some]
      exact ih (((i,bits i),xs (i,bits i))::l)

theorem unmarked (A : Forger I n) (bits : I → Bool) (ys xs : I × Bool → Z n)
    (t : ℕ) (l : Transcript (I × Bool) (Z n)) (r : ((I × Bool) × Z n) × Transcript (I × Bool) (Z n))
    (before : ∀ j ∈ l.map Prod.fst,mark bits j=false)
    (hr : run (adapt A bits) ys (fun j => some (xs j)) t l = some r) :
    ∀ j ∈ r.2.map Prod.fst,mark bits j=false := by
  induction t generalizing l with
  | zero => cases hr
  | succ t ih =>
    cases choice : A (fun i b => ys (i,b)) (unpack l) with
    | inr out =>
      obtain ⟨i,b,v⟩ := out
      simp [run,adapt,choice] at hr
      subst r
      exact before
    | inl i =>
      apply ih (((i,bits i),xs (i,bits i))::l) _ (by simpa [run,adapt,choice] using hr)
      intro j hj
      rcases List.mem_cons.mp hj with h|h
      · subst j; simp [mark]
      · exact before j h

noncomputable def invert (e : ℕ) (A : Forger I n) (bits : I → Bool) (t : ℕ)
    (challenge : Z n) (blinders : I × Bool → Z n) :=
  attack e (adapt A bits) t challenge blinders (mark bits)

theorem extraction (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e)
    (A : Forger I n) (bits : I → Bool) (t : ℕ) (root : (Z n)ˣ)
    (z : I × Bool → Z n) (j : I)
    (nonzero : ∀ v,exposed e ((root:Z n)^e) z (mark bits) v ≠ 0)
    (success : branch (·^e) A (fun i b => changeTable root (mark bits) z (i,b)) t bits j =
      some (!(bits j))) :
    ∃ x, invert e A bits t ((root:Z n)^e) z=some x ∧ x^e=(root:Z n)^e := by
  let xs := changeTable root (mark bits) z
  let ys := exposed e ((root:Z n)^e) z (mark bits)
  have images (i : I) (b : Bool) : ys (i,b) = (xs (i,b))^e := by
    simp [ys,xs,presented]
  unfold branch at success
  change (do
    let ((i,b,x),log) ← run A (fun i b => (xs (i,b))^e)
      (fun i => some (bits i,xs (i,bits i))) t []
    if i=j ∧ j ∉ log.map Prod.fst ∧ x^e=(xs (i,b))^e then some b else none) = _ at success
  cases hr : run A (fun i b => (xs (i,b))^e)
      (fun i => some (bits i,xs (i,bits i))) t [] with
  | none => simp [hr] at success
  | some r =>
    obtain ⟨⟨i,b,x⟩,l⟩ := r
    simp only [hr,Option.bind_some] at success
    change (if i=j ∧ j ∉ l.map Prod.fst ∧ x^e=(xs (i,b))^e then some b else none) = _ at success
    split at success
    next hv =>
      obtain ⟨rfl,_,hx⟩ := hv
      have hb := Option.some.inj success
      subst b
      have sim := adapt_run A bits ys xs t []
      simp only [images,unpack,List.map_nil,hr,Option.map_some] at sim
      apply RSARevealResidues.success p q e hp hq hne hn he hepos (adapt A bits) t root (mark bits)
        z _ x _ sim (by simp [mark,pack]) _ (hx.trans (images _ _).symm) (nonzero _)
      exact unmarked _ _ _ _ _ [] _ (by simp) sim
    next => contradiction

end Foundations.RSAFDHPairedInverter

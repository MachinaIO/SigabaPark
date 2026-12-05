import Definitions.Def_Foundations_ThresholdDec
import Definitions.Def_Foundations_ThresholdSig

/-! Boneh–Shoup §22.6, Games 22.9 and 22.11. Setup fixes fewer than t
corrupted servers. A signing query addresses one honest server and debits
that server once per message. In the decryption game only post-challenge
replies on the same associated data are debited, with repeated servers
counted once. Server indices are encoded in unary. -/
namespace Foundations.ThresholdGapGames
open SigabaNeo Threshold

abbrev Word := List Bool
structure State where
  keys : Option (Word × Word × Word) := none
  corrupt : Finset ℕ := ∅
  used : Word → Finset ℕ := fun _ => ∅
  challenged : Finset Word := ∅

noncomputable def setup (n t : ℕ) (gen : PMF (Word × Word × Word)) (w : Word) (s : State) : PMF (Word × State) := by
  classical
  exact match s.keys,decodeSet w with
  | none,some L => if L ⊆ Finset.Icc 1 n ∧ L.card<t then gen.map (fun k =>
      (encodeTuple [k.1,k.2.1,encodeTuple (sharesAt n k.2.2 L)],{s with keys := some k, corrupt := L}))
    else PMF.pure ([],s)
  | _,_ => PMF.pure ([],s)

def honest (n : ℕ) (s : State) (w : Word) :=
  w=unary w.length ∧ w.length ∈ Finset.Icc 1 n ∧ w.length ∉ s.corrupt

open Classical in
noncomputable def signOracle (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) :
    Fin 2 × Word → StateT State PMF Word := fun q s =>
  if q.1=ThresholdSig.setupOp then setup p.n p.t (ThresholdSig.keyGen p f) q.2 s else
  match s.keys,decodeArgs 2 q.2 with
  | some k,some [m,j] =>
    if ThresholdSig.IsMsg p m ∧ honest p.n s j then
      (ThresholdSig.sign p f (share p.n k.2.2 j.length) m).map fun z =>
        (z,{s with used := Function.update s.used m (insert j.length (s.used m))})
    else PMF.pure ([],s)
  | _,_ => PMF.pure ([],s)

noncomputable def signGame (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) (A : Machine 2) :
    PMF Bool := do
  let (o,s) ← A.runWith (signOracle p f) (ThresholdSig.paramsWord p) {}
  match s.keys,decodeArgs 2 o with
  | some k,some [m,z] =>
    return (decide (ThresholdSig.IsMsg p m) && decide ((s.corrupt ∪ s.used m).card<p.t) &&
      (← ThresholdSig.verify p f k.1 m z)==[true])
  | _,_ => return false

def sigSecure (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) :=
  ∀ A : Machine 2, WinBits p.secBits A.cost (prob (signGame p f A) (·=true))

def allowed (s : State) (t : ℕ) (d : Word) (i : ℕ) : Prop :=
  d ∉ s.challenged ∨ (s.corrupt ∪ insert i (s.used d)).card<t

open Classical in
noncomputable def next (s : State) (d : Word) (i : ℕ) :=
  if d ∈ s.challenged then {s with used := Function.update s.used d (insert i (s.used d))} else s

open Classical in
noncomputable def decOracle (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (b : Bool) :
    Fin 3 × Word → StateT State PMF Word := fun q s =>
  if q.1=ThresholdDec.setupOp then setup p.n p.t (ThresholdDec.keyGen p f) q.2 s else
  if q.1=ThresholdDec.encOp then
    match s.keys,decodeArgs 3 q.2 with
    | some k,some [m₀,m₁,d] =>
      if ThresholdDec.IsMsg p m₀ ∧ ThresholdDec.IsMsg p m₁ ∧ m₀.length=m₁.length ∧ ThresholdDec.IsAD p d then
        (ThresholdDec.enc p f k.1 (if b then m₁ else m₀) d).map fun c =>
          (c,{s with challenged := insert d s.challenged})
      else PMF.pure ([],s)
    | _,_ => PMF.pure ([],s)
  else
    match s.keys,decodeArgs 3 q.2 with
    | some k,some [c,d,j] =>
      if ThresholdDec.IsAD p d ∧ honest p.n s j ∧ allowed s p.t d j.length then
        (ThresholdDec.dec p f (share p.n k.2.2 j.length) c d).map fun z => (z,next s d j.length)
      else PMF.pure ([],s)
    | _,_ => PMF.pure ([],s)

def decSecure (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) :=
  ∀ A : Machine 3, IndistBits p.secBits A.cost
    (outputsOne (A.runWith (decOracle p f false) (ThresholdDec.paramsWord p) {}))
    (outputsOne (A.runWith (decOracle p f true) (ThresholdDec.paramsWord p) {}))

theorem next_below (s : State) (t : ℕ) (d : Word) (i : ℕ) (hd : d ∈ s.challenged)
    (h : allowed s t d i) : (s.corrupt ∪ (next s d i).used d).card<t := by
  simpa [next,hd] using h.resolve_left (not_not_intro hd)

theorem repeated_allowed (s : State) (t : ℕ) (d : Word) (i : ℕ)
    (h : i ∈ s.used d) (ht : (s.corrupt ∪ s.used d).card<t) : allowed s t d i :=
  Or.inr (by simpa [Finset.insert_eq_of_mem h] using ht)

end Foundations.ThresholdGapGames

import Definitions.Def_Foundations_ThresholdSig
import Definitions.Def_Foundations_Signature
import CslibFrontier.Probability.PMF.Bind

/-! Section 22.2.5. Attack Game 22.3 gives away every signing share except
the victim's. A successful forgery verifies, traces to the victim and uses
a fresh message. Game 22.4 compares the public key and adaptive coalition
signatures to those of an ordinary signature scheme. -/
namespace Foundations.ThresholdSigVariants
open SigabaNeo Threshold
abbrev Word := List Bool

noncomputable def traced (T : Machine) (pk m z : Word) :=
  (T.run (encodeTuple [pk,m,z])).map decodeSet

def traceCorrect (T : Machine) (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) :=
  ∀ k ∈ (ThresholdSig.keyGen p f).support, ∀ m J, ThresholdSig.IsMsg p m → IsIndexSet p.n p.t J →
    ∀ ss ∈ (ThresholdSig.signAt p f k.2.2 m J).support,
    ∀ out ∈ (ThresholdSig.combine p f k.2.1 m J ss).support,
    ∃ z, ThresholdSig.sigOf J out=some z ∧ traced T k.1 m z=PMF.pure (some J)

open Classical in
noncomputable def frameGame (T : Machine) (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig)
    (v : ℕ) (A : Machine 1) : PMF Bool := do
  let k ← ThresholdSig.keyGen p f
  let corrupt := (Finset.Icc 1 p.n).erase v
  let oracle := fun (q : Fin 1 × Word) (used : Finset Word) =>
    if ThresholdSig.IsMsg p q.2 then
      (ThresholdSig.sign p f (share p.n k.2.2 v) q.2).map fun z => (z,insert q.2 used)
    else PMF.pure ([],used)
  let (o,used) ← A.runWith oracle (encodeTuple [ThresholdSig.paramsWord p,unary v,k.1,k.2.1,
    encodeTuple (sharesAt p.n k.2.2 corrupt)]) ∅
  match decodeArgs 2 o with
  | some [m,z] =>
    if ThresholdSig.IsMsg p m ∧ m ∉ used then
      let acc ← ThresholdSig.verify p f k.1 m z
      let idx ← traced T k.1 m z
      return acc == [true] && idx.any (fun S => decide (v∈S))
    else return false
  | _ => return false

def accountable (T : Machine) (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) :=
  T.Deterministic ∧ traceCorrect T p f ∧ ∀ v ∈ Finset.Icc 1 p.n, ∀ A : Machine 1,
    WinBits p.secBits A.cost (prob (frameGame T p f v A) (·=true))

open Classical in
noncomputable def signingOracle (p : ThresholdSig.Params) (respond : Word → Finset ℕ → PMF Word) :
    Fin 1 × Word → StateT Unit PMF Word := fun q s =>
  match decodeArgs 2 q.2 with
  | some [m,j] =>
    match decodeSet j with
    | some J => if ThresholdSig.IsMsg p m ∧ IsIndexSet p.n p.t J then
        (respond m J).map (fun z => (z,s)) else PMF.pure ([],s)
    | none => PMF.pure ([],s)
  | _ => PMF.pure ([],s)

noncomputable def signTogether (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig)
    (k : Word × Word × Word) (m : Word) (J : Finset ℕ) : PMF Word := do
  let ss ← ThresholdSig.signAt p f k.2.2 m J
  let w ← ThresholdSig.combine p f k.2.1 m J ss
  pure ((ThresholdSig.sigOf J w).getD [])

noncomputable def privateGame (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig)
    (A : Machine 1) : PMF (Word × Unit) := do
  let k ← ThresholdSig.keyGen p f
  A.runWith (signingOracle p (signTogether p f k)) (encodeTuple [ThresholdSig.paramsWord p,k.1]) ()

noncomputable def ordinaryGame (p : ThresholdSig.Params) (f : Impl Signature.sig)
    (A : Machine 1) : PMF (Word × Unit) := do
  let sp : Signature.Params := ⟨p.secBits,p.msgLens⟩
  let k ← Signature.keyGen sp f
  A.runWith (signingOracle p (fun m _ => Signature.sign sp f k.2 m))
    (encodeTuple [ThresholdSig.paramsWord p,k.1]) ()

def privateAgainst (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig) :=
  ∀ A : Machine 1, IndistBits p.secBits A.cost (outputsOne (privateGame p f A))
    (outputsOne (ordinaryGame p s A))

theorem private_of_equal (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig)
    (he : ∀ A : Machine 1, privateGame p f A = ordinaryGame p s A) : privateAgainst p f s := by
  intro A
  rw [he]
  unfold IndistBits
  simp

theorem private_of_coupling (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig)
    (μ : PMF ((Word × Word × Word) × (Word × Word)))
    (hf : μ.map Prod.fst=ThresholdSig.keyGen p f) (hs : μ.map Prod.snd=Signature.keyGen ⟨p.secBits,p.msgLens⟩ s)
    (hpair : ∀ k ∈ μ.support, k.1.1=k.2.1 ∧
      ∀ m J, ThresholdSig.IsMsg p m → IsIndexSet p.n p.t J →
        signTogether p f k.1 m J=Signature.sign ⟨p.secBits,p.msgLens⟩ s k.2.2 m) :
    privateAgainst p f s := by
  apply private_of_equal
  intro A
  unfold privateGame ordinaryGame
  dsimp only
  rw [← hf,← hs]
  change (μ.map Prod.fst).bind _ = (μ.map Prod.snd).bind _
  rw [PMF.bind_map,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro k hk
  obtain ⟨hpk,hresp⟩ := hpair k hk
  have ho : signingOracle p (signTogether p f k.1) =
      signingOracle p (fun m _ => Signature.sign ⟨p.secBits,p.msgLens⟩ s k.2.2 m) := by
    funext w st
    unfold signingOracle
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    rename_i h
    rw [hresp _ _ h.1 h.2]
  simpa only [Function.comp_apply,ho,hpk]

/-- A single ordinary signature implementation must simulate every
admissible public threshold setting. -/
def privateScheme (allow : ThresholdSig.Params → Prop) (f : Impl ThresholdSig.sig) :=
  ∃ s : Impl Signature.sig, ∀ p, allow p → privateAgainst p f s

end Foundations.ThresholdSigVariants

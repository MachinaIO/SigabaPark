import Definitions.Def_Foundations_BLSForgery
import Definitions.Def_Foundations_AggregateSignature

/-!
# The two aggregate BLS chosen-message experiments

Boneh–Shoup Theorem 15.2, Games 15.2(a,b). The adversary chooses the
other public keys and may repeat keys and messages. The first construction
hashes the encoded public key together with the message. The second
uses a separate proof-of-possession hash on the bare key and verifies
every submitted proof. The group-valued hash functions are sampled
independently by the challenger. Key exponents used here are semantic
witnesses for decoding a valid public subgroup element. The simulator's
efficient transfer requirement is BLSArithmetic.Transfer.
-/
namespace Foundations.BLSAggregateROM
open SigabaNeo Cslib Pairing BLSGroupROM ROM

variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)

def keys : Finset Word := Finset.univ.image (fun a : Scalar P => P.val.g2 a.val)
abbrev Key := ↥(keys P)
def key (a : Scalar P) : Key P :=
  ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
def readKey (w : Word) : Option (Key P) :=
  if h : w ∈ keys P then some ⟨w,h⟩ else none
noncomputable def exponentOf (k : Key P) : Scalar P :=
  (Finset.mem_image.mp k.property).choose

abbrev Hash := Option (Key P) × I → Scalar P
abbrev PopHash := Key P → Scalar P

def digest (pop : Bool) (H : Hash (I := I) P) (k : Key P) (m : I) :=
  H ((if pop then none else some k),m)

def publicKey (pop : Bool) (J : PopHash P) (a : Scalar P) : Word :=
  if pop then encodeTuple [(key P a).val,P.val.g1 (a.val*(J (key P a)).val%P.val.q)]
  else (key P a).val

noncomputable def hashPort (pop : Bool) (H : Hash (I := I) P) (w : Word) : Option Word := do
  if pop then
    let j ← decodeBy code w
    return P.val.g1 (H (none,j)).val
  else
    let [u,m] ← decodeArgs 2 w | none
    let k ← readKey P u
    let j ← decodeBy code m
    return P.val.g1 (H (some k,j)).val

noncomputable def handler (pop : Bool) (Q : ℕ) (H : Hash (I := I) P) (J : PopHash P)
    (a : Scalar P) (query : Fin (if pop then 3 else 2) × Word) (signed : List I) :
    PMF (Word × List I) := PMF.pure <|
  if query.1.val = 0 then
    match decodeBy code query.2 with
    | some j =>
      if signed.length < Q then
        (P.val.g1 (a.val*(digest P pop H (key P a) j).val%P.val.q),j::signed)
      else ([],signed)
    | none => ([],signed)
  else if query.1.val = 1 then ((hashPort P code pop H query.2).getD [],signed)
  else (((readKey P query.2).map (fun k => P.val.g1 (J k).val)).getD [],signed)

open Classical in
noncomputable def parseKey (pop : Bool) (J : PopHash P) (w : Word) : Option (Key P) := do
  if pop then
    let [u,proof] ← decodeArgs 2 w | none
    let k ← readKey P u
    if BLSArithmetic.Accepts P (exponentOf P k) (J k) proof then return k else none
  else readKey P w

noncomputable def rhs (pop : Bool) (H : Hash (I := I) P) (entries : List (Key P × I)) : Ext :=
  entries.foldl (fun z (k,m) => P.val.mul z <|
    P.val.pair (BLSArithmetic.point P (digest P pop H k m).val)
      (P.val.smul2 (exponentOf P k).val P.val.gen2)) (P.val.lift 1)

def aggregateAccepts (pop : Bool) (H : Hash (I := I) P) (entries : List (Key P × I))
    (sig : Word) : Prop :=
  ∃ s : Scalar P, sig = P.val.g1 s.val ∧
    P.val.pair (BLSArithmetic.point P s.val) P.val.gen2 = rhs P pop H entries

open Classical in
noncomputable def finish (pop : Bool) (N : ℕ) (H : Hash (I := I) P) (J : PopHash P)
    (pk w : Word) (signed : List I) : Option (I × Finset I) := do
  let [ks,ms,sig] ← decodeArgs 3 w | none
  let kv ← AggregateSignature.decodeVec ks
  let mv ← AggregateSignature.decodeVec ms
  if kv.length ≠ mv.length ∨ N < kv.length then none else
    let chosen ← kv.mapM (parseKey P pop J)
    let msgs ← mv.mapM (decodeBy code)
    if aggregateAccepts P pop H (chosen.zip msgs) sig then
      let (_,fresh) ← (kv.zip msgs).find? (fun (u,j) => u = pk ∧ j ∉ signed)
      return (fresh,signed.toFinset)
    else none

noncomputable def experiment (pop : Bool) (Q N : ℕ)
    (A : Machine (if pop then 3 else 2)) : PMF (BLSMarking.Transcript I) := do
  let a ← uniformScalar P
  let H ← Probability.PMF.pi (fun _ : Option (Key P) × I => uniformScalar P)
  let J ← Probability.PMF.pi (fun _ : Key P => uniformScalar P)
  let pk := publicKey P pop J a
  let (w,signed) ← A.runWith (handler P code pop Q H J a) pk []
  return finish P code pop N H J pk w signed

theorem marked_aggregate (pop : Bool) (Q N : ℕ)
    (A : Machine (if pop then 3 else 2)) :
    prob (experiment P code pop Q N A) (BLSMarking.eligible Q) ≤ 2.72*((Q:ℝ)+1) *
      prob ((experiment P code pop Q N A).bind (BLSMarking.post Q)) (· = true) :=
  BLSMarking.transcript_loss _ _

end Foundations.BLSAggregateROM

import Definitions.Def_Foundations_FSCCARecordDecrypt
import Definitions.Def_Foundations_FSElGamalUnqueried

/-! # Mixed signed ElGamal batch continuation on retained ROM replay records
The public continuation parses the submitted list in order and performs
verification in the shared random oracle. It rejects malformed and invalid
proofs, handles the identity without extraction, and searches the retained
forks by address and original challenge for every other accepted ciphertext. -/
namespace Foundations.FSMixedDecrypt
open SigabaNeo Cslib ROM SigmaProtocol DLog FSCCAReplayRecords
open FSElGamalResponse
structure Cipher (P : ZpParams) where
  v : Schnorr.Stmt P
  e : Schnorr.Stmt P
  t : Word
  z : Word
noncomputable def parse (P : ZpParams) (word : Word) : Option (Cipher P) := do
  let [v,e,proof] ← decodeArgs 3 word | none
  let [t,z] ← decodeArgs 2 proof | none
  let x ← decodeBy (Schnorr.rel P).encY v
  let y ← decodeBy (Schnorr.rel P).encY e
  return ⟨x,y,t,z⟩
def point (P : ZpParams) (u : Word) (s : Cipher P) := address u ((Schnorr.rel P).encY s.v) ((Schnorr.rel P).encY s.e) s.t
def choose (q c z : Word) (r : Record) : Option (Word × Word) :=
  match r.fields with
  | some (x,a,b,some (d,some w)) => if q=x ∧ c=a ∧ z=b then some (d,w) else none
  | _ => none
def fork (P : ZpParams) (s : Cipher P) (c d w : Word) : FSElGamalBatch.Fork P :=
  ⟨s.v,(s.e.val : ZMod P.p),s.t,c,s.z,d,w⟩
def message (P : ZpParams) (x : ZMod P.p) := PKE.encResult (some (Schnorr.grp P x.val))
noncomputable def recover (P : ZpParams) (p : SigmaProtocol.Params) (coins : ℕ) (u : Schnorr.Stmt P)
    (rs : List Record) (s : Cipher P) (c : Word) : PMF Word :=
  if (s.v.val : ZMod P.p)=1 then PMF.pure (message P (s.e.val : ZMod P.p))
  else match rs.findSome? (choose (point P ((Schnorr.rel P).encY u) s) c s.z) with
    | none => PMF.pure (PKE.encResult none)
    | some (d,w) => (FSElGamalBatch.recover P p coins (u.val : ZMod P.p) (fork P s c d w)).map (message P)

def plain (P : ZpParams) (secret : ℕ) (s : Cipher P) :=
  message P ((s.e.val : ZMod P.p)*((s.v.val : ZMod P.p)^secret)⁻¹)
def verified (P : ZpParams) (p : SigmaProtocol.Params) (coins : ℕ) (u : Schnorr.Stmt P)
    (rs : List Record) (s : Cipher P) (c : Word) :=
  ∃ d w, rs.findSome? (choose (point P ((Schnorr.rel P).encY u) s) c s.z)=some (d,w) ∧
    FSElGamalBatch.Valid P p coins (fork P s c d w)

theorem recover_law (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins secret : ℕ) (cap : 2^p.chalLen≤P.q)
    (u : Schnorr.Stmt P) (key : (u.val : ZMod P.p)=Schnorr.gen P^secret) (rs : List Record) (s : Cipher P) (c : Word)
    (good : (s.v.val : ZMod P.p)≠1 → verified P p coins u rs s c) :
    recover P p coins u rs s c=PMF.pure (plain P secret s) := by
  unfold recover
  split
  · rename_i eq;simp [plain,eq]
  · rename_i ne;obtain ⟨d,w,hit,valid⟩ := good ne
    rw [hit,key]
    change PMF.map _ (FSElGamalBatch.recover _ _ _ _ _)=_
    rw [FSElGamalBatch.one P hv p coins cap secret _ valid,PMF.pure_map];rfl

noncomputable def run (P : ZpParams) (h : ROM.Params) (u : Schnorr.Stmt P)
    (openCipher : Cipher P → Word → PMF Word) : List Word → ROM.Game (List Word)
  | [] => fun s => PMF.pure ([],s)
  | x::xs => fun s =>
    let next := fun (w : Word) (s' : ROM.State) =>
      (run P h u openCipher xs s').map (fun r => (w::r.1,r.2))
    match parse P x with
    | none => next (PKE.encResult none) s
    | some ct =>
      (ROM.hash h false (point P ((Schnorr.rel P).encY u) ct) s).bind fun r =>
        if checks P ((Schnorr.rel P).encY ct.v) ct.t r.1 ct.z then
          (openCipher ct r.1).bind (fun m => next m r.2)
        else next (PKE.encResult none) r.2

theorem batch (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins secret : ℕ) (cap : 2^p.chalLen≤P.q)
    (h : ROM.Params) (u : Schnorr.Stmt P) (key : (u.val : ZMod P.p)=Schnorr.gen P^secret)
    (rs : List Record) (xs : List Word) (s : ROM.State)
    (good : ∀ x∈xs,∀ ct,parse P x=some ct → ∀ c,checks P ((Schnorr.rel P).encY ct.v) ct.t c ct.z=true →
      (ct.v.val : ZMod P.p)≠1 → verified P p coins u rs ct c) :
    run P h u (recover P p coins u rs) xs s=run P h u (fun ct _ => PMF.pure (plain P secret ct)) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have tail := fun s' => ih s' (fun w hw => good w (List.mem_cons_of_mem _ hw))
    simp only [run]
    cases hx : parse P x with
    | none => simp [tail]
    | some ct =>
      apply congrArg (PMF.bind _);funext r
      by_cases ck : checks P ((Schnorr.rel P).encY ct.v) ct.t r.1 ct.z=true
      · simp [ck,recover_law P hv p coins secret cap u key rs ct r.1 (good x (by simp) ct hx r.1 ck),tail]
      · simp [ck,tail]
end Foundations.FSMixedDecrypt

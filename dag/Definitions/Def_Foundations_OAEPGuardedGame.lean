import Definitions.Def_Foundations_OAEPData
import Definitions.Def_Foundations_ROMPKE
import Cslib.Crypto.Negligible
/-! # Guarded OAEP encryption and its adaptive ROM CCA game
The challenge uses the byte-aligned Fig. 12.7 formatting and an h-bit fresh
seed. Decryption applies the trapdoor inverse, checks the public image, and
decodes only canonical padded words. Public queries, encryption and decryption
share the bounded bit oracle. -/
namespace Foundations.OAEPGuardedGame
open scoped NNReal
open SigabaNeo Cslib ROM OAEPMaskingROM
structure Format where
  h : ℕ
  z : ℕ
  digest : Word
  digestWidth : digest.length=h
  seedBytes : h % 8=0
  dataBytes : z % 8=0
  capacity : h+16≤z

structure Trapdoor where
  t : TDF.Params
  impl : SigabaNeo.Impl TDF.sig

noncomputable def encrypt (f : Format) (T : Trapdoor) (pk m : Word) : ROM.Game Word := do
  let r ← StateT.lift (uniformWord f.h)
  let c ← pad f.h f.z r (OAEPData.block f.z f.digest m)
  StateT.lift (TDF.eval T.t T.impl pk (OAEPData.word f.h f.z c))

noncomputable def decrypt (f : Format) (T : Trapdoor) (pk sk c : Word) : ROM.Game (Option Word) := do
  let w ← StateT.lift (TDF.invert T.t T.impl sk c)
  let y ← StateT.lift (TDF.eval T.t T.impl pk w)
  if y≠c then return none
  match OAEPData.split f.h f.z w with
  | none => return none
  | some halves =>
    let v ← unpad f.h f.z halves
    return OAEPData.read f.z f.digest v.2

/-- Both ports operate with a challenge-ciphertext list, including repeat
ciphertexts; public hash requests use the final channel of runAdversary. -/
noncomputable def scheme (valid : Word → Bool) (enc : Word → ROM.Game Word)
    (dec : Word → ROM.Game (Option Word)) (b : Bool) (q : Fin 2 × Word) :
    StateT (List Word × ROM.State) PMF Word := fun s =>
  if q.1=PKE.encOp then
    match decodeArgs 2 q.2 with
    | some [m,n] => if valid m && valid n && decide (m.length=n.length) then
        (enc (if b then n else m) s.2).map fun r => (r.1,r.1::s.1,r.2)
      else PMF.pure ([],s)
    | _ => PMF.pure ([],s)
  else if q.2∈s.1 then PMF.pure ([],s)
  else (dec q.2 s.2).map fun r => (PKE.encResult r.1,s.1,r.2)

noncomputable def game (f : Format) (T : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen T.t T.impl).bind fun k =>
    ROM.runAdversary (params f.h f.z) A (scheme (fun m => decide (OAEPData.valid f.z f.digest m))
      (encrypt f T k.1) (decrypt f T k.1 k.2) b)
      (encodeTuple [TDF.paramsWord T.t,unary f.h,unary f.z,f.digest,k.1]) ([],ROM.empty)

def poly (s : ℕ → ℕ) := ∃ K d : ℕ,∀ n,s n≤K*(n+1)^d
def uniformDomain (f : Format) (T : Trapdoor) :=
  ∀ k∈(TDF.keyGen T.t T.impl).support,TDF.samp T.t T.impl k.1 =
    (uniformWord (f.h+f.z)).map (List.replicate 8 false ++ ·)

noncomputable def advantage (f : Format) (T : Trapdoor) (A : Machine 3) : ℝ≥0 :=
  Real.toNNReal |outputsOne (game f T A false)-outputsOne (game f T A true)|

def partialHard (f : ℕ → Format) (T : ℕ → Trapdoor) := ∀ A : ℕ → Machine,
  poly (fun n => (A n).cost) → Crypto.Negligible (fun n =>
    Real.toNNReal (TDF.powAdv (List.drop (8+(f n).h)) (T n).t (T n).impl (A n)))

/-- Positive guarded formulation of Theorem 12.13 over uniformly sampled
OAEP inputs. The partial one-way target is the rightmost z bits. -/
def Security : Prop := ∀ (f : ℕ → Format) (T : ℕ → Trapdoor),
  (∀ n,TDF.Correct (T n).t (T n).impl ∧ uniformDomain (f n) (T n)) →
  poly (fun n => (f n).h+(f n).z+(T n).t.secBits+TDF.cost (T n).impl) →
  Crypto.Negligible (fun n => ((2:ℝ≥0)^(f n).h)⁻¹) → partialHard f T →
  ∀ A : ℕ → Machine 3,poly (fun n => (A n).cost) →
    Crypto.Negligible (fun n => advantage (f n) (T n) (A n))
end Foundations.OAEPGuardedGame

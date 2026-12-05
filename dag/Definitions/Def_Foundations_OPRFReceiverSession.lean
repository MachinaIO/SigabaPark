import Definitions.Def_Foundations_OPRFReceiverGroupLaw
import Definitions.Def_Foundations_OPRFDHNonceTape

/-! # The honest OPRF2 receiver with shared state across all three queries
The packed-nonce sampler, blinding compiler and unblinding compiler execute
their actual tapes. The three handlers represent the first hash, sender and
last hash. Their hidden state is threaded unchanged by local machine runs.
The equality holds even for a malicious stateful sender with admitted group replies. -/
namespace Foundations.OPRFReceiverArithmetic
open SigabaNeo Cslib OPRFRegisterPower OPRFDHNonceTape
variable {p q : ℕ} [Fact q.Prime] [NeZero p] {X Y S : Type}

noncomputable def localSample {α : Type} (μ : PMF α) : StateT S PMF α := StateT.lift μ
private theorem draw {α β : Type} (μ : PMF α) (f : α → StateT S PMF β) (s : S) :
    (localSample μ >>= f) s = μ.bind fun a => f a s := by
  change ((μ.bind fun a => PMF.pure (a,s)).bind _) = _
  simp [PMF.bind_bind]
private theorem step {α β : Type} (μ : StateT S PMF α) (f : α → StateT S PMF β) (s : S) :
    (μ >>= f) s = (μ s).bind fun t => f t.1 t.2 := rfl

noncomputable def decodeUnit (p : ℕ) [NeZero p] (w : List Bool) : (ZMod p)ˣ :=
  open scoped Classical in
  if h : IsUnit ((SigabaNeo.Lattices.Algo.val w : ℕ) : ZMod p) then h.unit else 1

private theorem parseUnit (w : ℕ) (x : (ZMod p)ˣ) (cap : p≤2^w) :
    decodeUnit p (num w (residue x))=x := by
  classical
  have v := (x : ZMod p).val_lt
  simp only [decodeUnit,num,ModArith.toBits_lt_val (v.trans_le cap),residue,ZMod.natCast_zmod_val]
  rw [dif_pos x.isUnit]
  exact Units.ext x.isUnit.unit_spec

noncomputable def session (w b t : ℕ) (g u : (ZMod p)ˣ) (x : X)
    (hash₁ : X → StateT S PMF (ZMod p)ˣ) (sender : (ZMod p)ˣ → StateT S PMF (ZMod p)ˣ)
    (hash₂ : X × (ZMod p)ˣ → StateT S PMF Y) : StateT S PMF Y := do
  let packed ← localSample ((OPRFDHNonceTape.machine q b t).run [])
  let (r,τ) := OPRFDHNonceTape.read q packed
  let a ← hash₁ x
  let v ← localSample ((blind w p).M.run (packet w (residue a) (residue g) (r : ZMod q).val τ.val))
  let z ← sender (decodeUnit p v)
  let o ← localSample ((unblind w p q).M.run (packet w (residue z) (residue u) (r : ZMod q).val τ.val))
  hash₂ (x,decodeUnit p o)

noncomputable def protocol (w b t : ℕ) (g u : (ZMod p)ˣ) (x : X)
    (hash₁ : X → StateT S PMF (ZMod p)ˣ) (sender : (ZMod p)ˣ → StateT S PMF (ZMod p)ˣ)
    (hash₂ : X × (ZMod p)ˣ → StateT S PMF Y) : StateT S PMF Y := do
  let (r,τ) ← localSample (nonces q b t)
  let a ← hash₁ x
  let z ← sender (a^(r : ZMod q).val*g^τ.val)
  hash₂ (x,(z/u^τ.val)^((r⁻¹ : (ZMod q)ˣ) : ZMod q).val)

theorem session_law (w b t : ℕ) (hp : 1<p) (room : 2*p≤2^w) (qp : q≤p)
    (g u : (ZMod p)ˣ) (hu : u^q=1) (x : X) (hash₁ : X → StateT S PMF (ZMod p)ˣ)
    (sender : (ZMod p)ˣ → StateT S PMF (ZMod p)ˣ) (hash₂ : X × (ZMod p)ˣ → StateT S PMF Y) (s : S) :
    session (q:=q) w b t g u x hash₁ sender hash₂ s = protocol (q:=q) w b t g u x hash₁ sender hash₂ s := by
  unfold session protocol nonces
  rw [draw,draw,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext packed
  simp only [Function.comp_apply]
  rw [step,step]
  apply congrArg (PMF.bind _)
  funext a
  rw [draw,blind_group w hp room qp,PMF.pure_bind,parseUnit _ _ (by omega),step,step]
  apply congrArg (PMF.bind _)
  funext z
  rw [draw,unblind_group w hp room qp _ _ hu,PMF.pure_bind,parseUnit _ _ (by omega)]

end Foundations.OPRFReceiverArithmetic

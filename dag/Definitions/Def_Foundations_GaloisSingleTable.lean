import Definitions.Def_Foundations_GaloisNonceIntegrity

/-! Section 9.7, full-tag integrity for GCM with one uniform 128-bit block
function. Nonces and plaintexts are selected from previous ciphertexts and
tags. The chosen final nonce is verified against the very same table. -/
namespace Foundations.GaloisSingleTable
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisCounter GaloisAdaptiveDomains
open GaloisPolynomial GaloisConcreteEncoding GaloisConcreteField GaloisNonceTranscript
abbrev Pads := Nonce × Index → R
abbrev Parts := Pads × (R × (Nonce → R))

noncomputable def parts : (Slot → R) ≃ Parts where
  toFun u := (fun a => u (.inr (.inr a)), u (.inl ()),fun n => u (.inr (.inl n)))
  invFun p := Sum.elim (fun _ => p.2.1) (Sum.elim p.2.2 p.1)
  left_inv u := by funext s; rcases s with ⟨⟩| (n|a) <;> rfl
  right_inv p := rfl

noncomputable def emptyMask (d : Pads) : Addr → R := restore (parts.symm (d,0,fun _ => 0))

theorem payload_eq (f : Addr → R) (n : Nonce) (p : Packet) :
    transform block f n p.val=transform block (emptyMask (parts (f ∘ location)).1) n p.val := by
  have he (a : Addr) (ha : a ∈ payloadCalls n ((p.val.ct.length+15)/16)) :
      f a=emptyMask (parts (f ∘ location)).1 a := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    let s : Slot := .inr (.inr (n,⟨i.val,lt_of_lt_of_le i.isLt p.property⟩))
    change f (location s) = restore (parts.symm _) (location s)
    rw [restore,left]
    rfl
  simp only [transform,GaloisBlockQueries.stream_on block f _ n _ he]

abbrev Ask := Log R → PMF (Nonce × Packet)
abbrev Submit := Log R → PMF (Candidate R)
noncomputable def ciphertexts (f : Addr → R) (ask : Ask) (l : Log R) :=
  (ask l).map fun z => (z.1,transform block f z.1 z.2.val)

noncomputable def play (B Q : ℕ) (ask : Ask) (submit : Submit) (f : Addr → R) :=
  tablePlay GaloisNonceIntegrity.hash (f reserved) (fun n => f (mask n)) B
    (ciphertexts f ask) submit Q []

noncomputable def separated (B Q : ℕ) (ask : Ask) (submit : Submit) (p : Parts) :=
  tablePlay GaloisNonceIntegrity.hash p.2.1 p.2.2 B (ciphertexts (emptyMask p.1) ask) submit Q []

theorem same (B Q : ℕ) (ask : Ask) (submit : Submit) (f : Addr → R) :
    play B Q ask submit f = separated B Q ask submit (parts (f ∘ location)) := by
  unfold play separated
  have h : ciphertexts f ask = ciphertexts (emptyMask (parts (f ∘ location)).1) ask := by
    funext l
    unfold ciphertexts
    apply congrArg (fun g => (ask l).map g)
    funext z
    rw [payload_eq f z.1 z.2]
  rw [h]
  rfl

noncomputable def typed (g : GaloisBlockQueries.Bits → GaloisBlockQueries.Bits) : Addr → R :=
  bits.symm ∘ g ∘ GaloisBlockQueries.wire

theorem random_law :
    (uniformOfFintype (PRF.Funs 128 128)).map typed = uniformOfFintype (Addr → R) :=
  uniformOfFintype_map_equiv (Equiv.arrowCongr GaloisBlockQueries.wire.symm bits.symm.toEquiv)

theorem bound (B Q : ℕ) (ask : Ask) (submit : Submit) :
    prob ((uniformOfFintype (PRF.Funs 128 128)).bind (fun g => play B Q ask submit (typed g))) (·=true) ≤
      ((B+1 : ℕ) : ℝ)/2^128 := by
  have inj : Function.Injective location := fun a b e =>
    Option.some.inj ((left a).symm.trans ((congrArg readSlot e).trans (left b)))
  have hl : (uniformOfFintype (Addr → R)).map (fun f => parts (f ∘ location)) = uniformOfFintype Parts := by
    rw [← uniformOfFintype_map_equiv parts,← uniformOfFintype_map_comp (R:=R) inj,PMF.map_comp]
    rfl
  have eq : (uniformOfFintype (PRF.Funs 128 128)).bind (fun g => play B Q ask submit (typed g)) =
      (uniformOfFintype Pads).bind fun d => GaloisNonceIntegrity.game B Q (ciphertexts (emptyMask d) ask) submit := by
    calc
      _ = ((uniformOfFintype (PRF.Funs 128 128)).map typed).bind (play B Q ask submit) := by rw [PMF.bind_map]; rfl
      _ = ((uniformOfFintype (Addr → R)).map (fun f => parts (f ∘ location))).bind (separated B Q ask submit) := by
        rw [random_law,PMF.bind_map]; exact congrArg (PMF.bind _) (funext (same B Q ask submit))
      _ = _ := by
        rw [hl,← uniformOfFintype_prod Pads (R × (Nonce → R)),← uniformOfFintype_prod R (Nonce → R)]
        simp [GaloisNonceIntegrity.game,separated,PMF.bind_map,PMF.bind_bind,Function.comp_def]
  rw [eq]
  apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
  exact fun d => GaloisNonceIntegrity.secure B Q _ _

end Foundations.GaloisSingleTable

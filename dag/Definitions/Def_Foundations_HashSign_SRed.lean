import Definitions.Def_Foundations_HashSign_SRuns
import Definitions.Def_Foundations_HashSign_SParse
import Definitions.Def_Foundations_HashSign_SClock
import Definitions.Def_Foundations_HashSign_SignMachine

/-!
# Hash-and-sign (Theorem 13.1): the signature adversary `B_S` as an explicit machine

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). For **any** signature implementation `s`, hash
implementation `hI` and adversary `A : Machine 1` against `S'`, this file builds the signature
adversary `B_S = machBS … A : Machine 1` against `S` and proves its reduction law
`HashSign.SReductionLaw` (`sReductionLaw_machBS`).

## The machine

  `B_S = fwdMachine (HfS sp) (submit (outQuery (clk (fetch A) L La) La) Nx) (encS ([], [])) Q La`

* `fetch A` (`Def_Foundations_ElGamal_Fetch`): `A` gets its input by a query on channel `1`;
* `clk · L La` (`Def_Foundations_HashSign_SClock`): a clocked copy (it always halts);
* `outQuery · La` (`Def_Foundations_OutQuery`): `A`'s output is submitted on channel `3` and the
  answer is the output;
* `submit · Nx` (`Def_Foundations_InputSubmit`, `Def_Foundations_HaltKit`): `B_S`'s input
  `(params, pk)` is first submitted on channel `4`;
* `fwdMachine (HfS sp)` (`Def_Foundations_InlineForward`): the five channels are answered by the
  routines of `Def_Foundations_HashSign_SOracle`, realizing the joint oracle `ojS`; the handler
  state `(Λ, pk)` starts at `([], [])`; channel `0` queries `B_S`'s signing challenger.

## The law

Against the signing challenger `O'` of `S` with the key `sk`, on `(params, pk)`: the input query
draws `Λ = dec1 W`, `W ← P` (that is `Λ ←R P`) and stores `pk`; the fetch answers
`advInput Λ pk`; `A`'s signing queries `m` are answered as `sEmu`: `O'(H(Λ, m))` if `m ∈ M'`
(`oj0_eq`); `A`'s output `w` (at most `A.time` bits) is answered by `postS Λ w`, which is
`(H(Λ, m), σ)` on `w = (m, σ)` (`postS_spec`, the property `PostS`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

section Red

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- The largest message length of `H`. -/
def maxMsg : ℕ := pH.msgLens.sup id

/-- The clock of the key generator of `S`. -/
def Gt : ℕ := (s.machine Signature.Alg.keyGen).time

/-- The bound of `B_S`'s input `encodeTuple [params, pk]`. -/
def Nx : ℕ := 2 * (Signature.paramsWord pS).length + 2 * Gt s + 2

/-- The query prefix of the routines. -/
def Lr (A : Machine 1) : ℕ := A.time + Nx pS s + maxMsg pH

/-- The bound of the routines. -/
def Nr (A : Machine 1) : ℕ :=
  Lr pS pH s A + 2 + (CRHash.paramsWord pH).length +
    (Signature.paramsWord (HashSign.params secBits pH)).length + (hI.machine CRHash.Alg.hash).time +
    (hI.machine CRHash.Alg.setup).time + HashSign.sigCap s + Gt s

/-- **The parameters of the routines.** -/
noncomputable def spr (A : Machine 1) : SPar where
  pwH := CRHash.paramsWord pH
  pwP := Signature.paramsWord (HashSign.params secBits pH)
  Ls := pH.msgLens.toList
  L := Lr pS pH s A
  N := Nr secBits pS pH s hI A
  H := hI.machine CRHash.Alg.hash
  P := hI.machine CRHash.Alg.setup

theorem spr_H (A : Machine 1) : (spr secBits pS pH s hI A).H = hI.machine CRHash.Alg.hash := rfl
theorem spr_P (A : Machine 1) : (spr secBits pS pH s hI A).P = hI.machine CRHash.Alg.setup := rfl
theorem spr_pwH (A : Machine 1) : (spr secBits pS pH s hI A).pwH = CRHash.paramsWord pH := rfl
theorem spr_pwP (A : Machine 1) :
    (spr secBits pS pH s hI A).pwP = Signature.paramsWord (HashSign.params secBits pH) := rfl
theorem spr_Ls (A : Machine 1) : (spr secBits pS pH s hI A).Ls = pH.msgLens.toList := rfl
theorem spr_L (A : Machine 1) : (spr secBits pS pH s hI A).L = Lr pS pH s A := rfl
theorem spr_N (A : Machine 1) : (spr secBits pS pH s hI A).N = Nr secBits pS pH s hI A := rfl

theorem spr_good (A : Machine 1) : (spr secBits pS pH s hI A).Good where
  hL := by simp only [spr, Nr]; omega
  hH := by simp only [spr, Nr]; omega
  hP := by simp only [spr, Nr]; omega
  hwH := by simp only [spr, Nr]; omega
  hwP := by simp only [spr, Nr]; omega

/-- The common clock of the routines. -/
noncomputable def QS (sp : SPar) : ℕ := ∑ o, (HfS sp o).time

theorem hQS (sp : SPar) (o : Fin 5) : (HfS sp o).time ≤ QS sp :=
  Finset.single_le_sum (f := fun o => (HfS sp o).time) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ o)

/-- The inner machine with five channels. -/
noncomputable def A5 (A : Machine 1) : Machine 5 :=
  InSubmit.submit (OutQ.outQuery (clk (Fetch.fetch A) (spr secBits pS pH s hI A).L
    (spr secBits pS pH s hI A).La) (spr secBits pS pH s hI A).La) (Nx pS s)

/-- **The signature adversary `B_S`.** -/
noncomputable def machBS (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfS (spr secBits pS pH s hI A)) (A5 secBits pS pH s hI A) (encS ([], []))
    (QS (spr secBits pS pH s hI A)) (spr secBits pS pH s hI A).La

/-- **The post-processing**: on the outputs of at most `L + 1` bits, the answer of channel `3`;
otherwise the ideal `(H(Λ, m), σ)`. -/
noncomputable def postS (sp : SPar) (Λ w : List Bool) : PMF (List Bool) :=
  if w.length ≤ sp.L + 1 then
    (sp.H.run (encodeTuple [sp.pwH, Λ, MultiTapeTM.unframe w])).map fun W =>
      (MultiTapeTM.frame (StreamCipher.dec1 W) ++ MultiTapeTM.dropFrame w).take sp.La
  else PMF.pure (encodeTuple [HashSign.hashFn pH hI Λ (MultiTapeTM.unframe w),
    MultiTapeTM.unframe (MultiTapeTM.dropFrame w)])

/-- The hash machine on `(pwH, Λ, m)` is the point mass at the encoded digest. -/
theorem run_H_bind {α : Type} (Λ m : List Bool) (F : List Bool → PMF α) :
    ((hI.machine CRHash.Alg.hash).run (encodeTuple [CRHash.paramsWord pH, Λ, m])).bind
        (fun W => F (StreamCipher.dec1 W)) = F (HashSign.hashFn pH hI Λ m) := by
  have h := HashSign.hash_eq pH hI Λ m
  rw [CRHash.hash, Glue.out1_eq_map _ _ (by decide)] at h
  have e : (fun W => F (StreamCipher.dec1 W)) = F ∘ StreamCipher.dec1 := rfl
  rw [e, ← PMF.bind_map, h, PMF.pure_bind]

theorem run_H_map {α : Type} (Λ m : List Bool) (f : List Bool → α) :
    ((hI.machine CRHash.Alg.hash).run (encodeTuple [CRHash.paramsWord pH, Λ, m])).map
        (fun W => f (StreamCipher.dec1 W)) = PMF.pure (f (HashSign.hashFn pH hI Λ m)) := by
  rw [← PMF.bind_pure_comp]
  exact run_H_bind pH hI Λ m (fun d => PMF.pure (f d))

theorem hashFn_le (Λ m : List Bool) :
    (HashSign.hashFn pH hI Λ m).length ≤ (hI.machine CRHash.Alg.hash).time := by
  have h := HashSign.hash_eq pH hI Λ m
  rw [CRHash.hash, Glue.out1_eq_map _ _ (by decide)] at h
  have hm : HashSign.hashFn pH hI Λ m ∈ (((hI.machine CRHash.Alg.hash).run
      (encodeTuple (CRHash.paramsWord pH :: [Λ, m]))).map StreamCipher.dec1).support := by
    rw [h]; simp
  rw [PMF.mem_support_map_iff] at hm
  obtain ⟨W, hW, hWe⟩ := hm
  rw [← hWe]
  exact (length_dec1_le W).trans (length_le_time_of_mem _ _ W hW)

/-- **The post-processing has the property `PostS`.** -/
theorem postS_spec (A : Machine 1) :
    HashSign.PostS pH hI (postS pH hI (spr secBits pS pH s hI A)) := by
  intro Λ m σ _
  have hw : MultiTapeTM.unframe (encodeTuple [m, σ]) = m := by
    rw [encodeTuple_two, MultiTapeTM.unframe_frame_append]
  have hd : MultiTapeTM.dropFrame (encodeTuple [m, σ]) = MultiTapeTM.frame σ := by
    rw [encodeTuple_two, MultiTapeTM.dropFrame_frame_append]
  unfold postS
  split_ifs with hl
  · rw [hw, hd, spr_H, spr_pwH]
    rw [run_H_map pH hI Λ m (fun d => (MultiTapeTM.frame d ++
      MultiTapeTM.frame σ).take (spr secBits pS pH s hI A).La)]
    have h1 := hashFn_le pH hI Λ m
    have h2 : (encodeTuple [m, σ]).length ≤ (spr secBits pS pH s hI A).L + 1 := hl
    rw [len_enc2] at h2
    rw [List.take_of_length_le, encodeTuple_two]
    simp only [List.length_append, MultiTapeTM.length_frame, SPar.La, spr, Nr] at h1 h2 ⊢
    omega
  · rw [hw, hd, MultiTapeTM.unframe_frame]

end Red

end Foundations.HashSignS

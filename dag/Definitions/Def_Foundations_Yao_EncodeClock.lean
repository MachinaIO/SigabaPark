import Definitions.Def_Foundations_Impl_Yao_Secure
import Definitions.Def_Foundations_Impl_EtM
import Definitions.Def_Foundations_MachineKit
import SigabaNeoStd.Machines.Prog.Lookup
import SigabaNeoStd.Machines.Prog.LoadB

/-!
# The fixed clock obstruction to Yao's all-input Encode law

A well-framed encoding word can contain arbitrarily long tokens. Even the empty input
selects the constant wire's true token. Its framed output can exceed the Encode clock.
A deterministic program printing one framed zero word witnesses the PRF premises.
-/

namespace Foundations.Yao

open SigabaNeo SigabaNeo.Tape

theorem not_laws_of_encode_clock (p : Garbling.Params) (ι κ : ℕ)
    (F : List Bool → List Bool → List Bool) (impl : Impl Garbling.sig) : ¬ Laws p ι κ F impl := by
  intro h
  let M := impl.machine Garbling.Alg.encode
  let token := List.replicate M.time true
  let pair := pairW (fun _ _ => token) 0
  let e := encodeTuple (List.replicate (p.inputs + 1) pair)
  have he : encodeFn p e [] = encodeTuple [token] := by
    unfold encodeFn e
    rw [decodeArgs_encodeTuple' _ (List.length_replicate ..)]
    simp [List.replicate_succ, pair, pick_pairW]
  have hs : encodeTuple [token] ∈ (Garbling.encode p impl e []).support := by
    rw [h.encode, he]
    simp
  have hlen : (Garbling.sig Garbling.Alg.encode).outputs.length = 1 := rfl
  simp only [Garbling.encode, out1, Impl.run, PMF.map_comp, PMF.mem_support_map_iff, hlen] at hs
  obtain ⟨w, hw, heq⟩ := hs
  have hb := (EtM.length_decode_le w).trans (EtM.length_run_le M _ _ hw)
  change (decodeTuple 1 w).getD 0 [] = encodeTuple [token] at heq
  rw [heq, Prog.encodeTuple_single, Prog.length_frame] at hb
  simp [token] at hb
  omega

/-- A coin-free printer for a constant PRF of the prescribed output length. -/
def zeroPRFProg (κ : ℕ) : XProg 2 :=
  .prog (Prog.putW 1 (encodeTuple [List.replicate (κ + 1) false]))

noncomputable def zeroPRFImpl (κ : ℕ) : Impl PRF.sig where
  machine _ := (zeroPRFProg κ).toMachineB 0 1 0
  deterministic _ _ := XProg.deterministic_toMachineB (zeroPRFProg κ) (Prog.coinFree_putW _ _) _ _ _

theorem eval_zeroPRFImpl (k κ ι : ℕ) (a z : List Bool) :
    PRF.eval (prfParams k κ ι) (zeroPRFImpl κ) a z = PMF.pure (List.replicate (κ + 1) false) := by
  simp only [PRF.eval, PRF.evalWith, out1, Impl.run, zeroPRFImpl]
  rw [XProg.run_toMachineB (zeroPRFProg κ) (Prog.wf_putW _ _), Kit.law_eq_run_flat_of_coinFree (zeroPRFProg κ)
    (Prog.coinFree_putW _ _)]
  simp only [PMF.pure_map, zeroPRFProg, XProg.flat, Prog.run_putW, Function.update_self]
  let word := List.replicate (κ + 1) false
  change PMF.pure ((decodeTuple [word].length (encodeTuple [word])).getD 0 []) = PMF.pure word
  rw [decodeTuple_encodeTuple]
  rfl

theorem zeroPRF_spec (k κ ι : ℕ) :
    PRFComputes (prfParams k κ ι) (zeroPRFImpl κ) (fun _ _ => List.replicate (κ + 1) false) ∧
      PRF.WellFormed (prfParams k κ ι) (zeroPRFImpl κ) := by
  refine ⟨fun a z _ _ => eval_zeroPRFImpl k κ ι a z, ?_⟩
  intro a z _ _ y hy
  rw [eval_zeroPRFImpl] at hy
  simp at hy
  simp [hy, prfParams]

end Foundations.Yao

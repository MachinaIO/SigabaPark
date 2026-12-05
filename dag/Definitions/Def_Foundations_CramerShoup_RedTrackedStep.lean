import Definitions.Def_Foundations_CramerShoup_RedLogStep

/-! # The TCR query channel updates the witness before answering decryption -/
namespace Foundations.CSM.TrackedStep
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState SeedTrace CramerShoup
open Physical
variable (C : Comp)

theorem tracked {U : Type} (t : ℕ) (p : Seed) (l : Log) (v : Valid C false t p)
    (hl : SeedTrace.Fits C l) (q : Word) (u : U) :
    localO C false ((WitnessChannel.body C false).andThenLin (LocalDecrypt.body C false))
        (inspectCap C) q (pack C false p l) u =
      (LogOracle.decLaw C false p l (LogOracle.clip C q)).map
        (fun a => (a,pack C false p (LogOracle.hit C true p (LogOracle.clip C q) l,l.2),u)) := by
  let x := LogOracle.clip C q
  let s := data C false p l
  let l' : Log := (LogOracle.hit C true p x l,l.2)
  have hs := fits C false t p l v hl
  have hW := WitnessChannel.run C false s p.r x hs rfl (LogOracle.length_clip C q)
    (rest_bounds C v.group t v.sampled).1 (length_elt ..) (length_elt ..) hl.1
  change (WitnessChannel.body C false).run (encodeTuple [pack C false p l,x]) =
    PMF.pure (encodeTuple [pack C false p l',x]) at hW
  have hl' : SeedTrace.Fits C l' := ⟨LogOracle.hit_length C true p x l hl,hl.2⟩
  have hd := LogStep.dec C false t p l' v hl' q u
  change _ = (LogOracle.decLaw C false p l x).map (fun a => (a,pack C false p l',u)) at hd
  rw [← hd]
  unfold localO output
  change PMF.map _ (PMF.map _ (((WitnessChannel.body C false).andThenLin (LocalDecrypt.body C false)).run
    (encodeTuple [pack C false p l,x]))) = _
  rw [Machine.run_andThenLin,hW,PMF.pure_bind]
  rfl

end Foundations.CSM.TrackedStep

import Definitions.Def_Foundations_BallotProofCompression

/-! Compact ballot generation and its witness-free simulator. A fresh
challenge can be programmed into a shared oracle without changing the joint
law of the compact proof, programmed coordinate, and programmed value. -/
namespace Foundations.BallotProofGeneration
open Cslib ElGamalStatementSigma BallotProofCompression Probability.PMF
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
variable (g : G) (ι : C ↪ ZMod q)
def encrypt (key : G) (r : ZMod q) (b : Bool) : Cipher G := (key,r • g,r • key + if b then g else 0)
def wit (r : ZMod q) (b : Bool) : Sum (ZMod q) (ZMod q) := if b then .inr r else .inl r

theorem valid (key : G) (r : ZMod q) (b : Bool) :
    (bitP g ι).rel (wit r b) (choices g (encrypt g key r b)) := by
  cases b <;> simp [bitP,SigmaCompose.orP,wit,choices,cp,RepeatedID.liftProtocol,encrypt]

noncomputable def prove (H : Cipher G → First G → C) (key : G) (r : ZMod q) (b : Bool) :=
  let y := encrypt g key r b
  ((bitP g ι).prover (wit r b) (choices g y)).map fun row =>
    let c := H y row.1
    compact c (row.2 c)

theorem correct (H : Cipher G → First G → C) (key : G) (r : ZMod q) (b : Bool) :
    ∀ u ∈ (prove g ι H key r b).support, accepts g ι H (encrypt g key r b) u := by
  let y := encrypt g key r b
  rintro u hu
  obtain ⟨row,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  let c := H y row.1
  have hz := SigmaCompose.Protocol.correct_of_hvzk _ (bit_laws g ι).2 _ _ (valid g ι key r b) c
    (row.1,row.2 c) ((PMF.mem_support_map_iff ..).mpr ⟨row,hr,rfl⟩)
  apply (expanded ..).mpr
  exact ⟨row.1,c,hz,rfl,rfl⟩

abbrev Log (G C : Type) := List ((Cipher G × First G) × C)

def output (y : Cipher G) (tab : Log G C) (c : C) (v : First G × (C × ZMod q × ZMod q)) :=
  (compact c v.2,((y,v.1),c)::tab)

noncomputable def simulated (y : Cipher G) (tab : Log G C) :=
  (uniformOfFintype C).bind fun c => ((bitP g ι).sim (choices g y) c).map (output y tab c)

noncomputable def programmed (key : G) (r : ZMod q) (b : Bool) (tab : Log G C) :=
  let y := encrypt g key r b
  ((bitP g ι).prover (wit r b) (choices g y)).bind fun row =>
    (uniformOfFintype C).map fun c => output y tab c (row.1,row.2 c)

theorem fresh_law (key : G) (r : ZMod q) (b : Bool) (tab : Log G C) :
    programmed g ι key r b tab=simulated g ι (encrypt g key r b) tab := by
  unfold programmed simulated
  dsimp only
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext c
  rw [(bit_laws g ι).2.2 _ _ (valid g ι key r b) c]
  simp [SigmaCompose.Protocol.view,PMF.bind_map,Function.comp_def]

end Foundations.BallotProofGeneration

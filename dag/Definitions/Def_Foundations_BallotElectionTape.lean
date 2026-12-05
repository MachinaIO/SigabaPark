import Definitions.Def_Foundations_BallotBoardIntegrity

/-! The finite-precision election is a deterministic evaluation of a single
uniform bit tape of length (1 + 5n)t. Each voter consumes the same number of
bits on a random-oracle hit as on a miss. -/
namespace Foundations.BallotElectionTape
open SigabaNeo Cslib Probability.PMF SigabaNeo.Lattices.Algo
open BallotElectionHybrid BallotElectionBits BallotProofGeneration ElGamalBitCoins
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
abbrev W := List Bool

structure Reader (A : Type) where
  bits : ℕ
  eval : W → A

noncomputable def law {A : Type} (r : Reader A) := (BitString.uniformList r.bits).map r.eval

def join {A B D : Type} (r : Reader A) (s : Reader B) (f : A → B → D) : Reader D :=
  ⟨r.bits+s.bits,fun w => f (r.eval (w.take r.bits)) (s.eval (w.drop r.bits))⟩

theorem join_law {A B D : Type} (r : Reader A) (s : Reader B) (f : A → B → D) :
    law (join r s f)=(law r).bind fun a => (law s).map (f a) := by
  simp only [law,join,BitString.uniformList_add,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  apply Probability.PMF.map_congr_on_support
  intro z _
  have hl := BitString.length_of_mem_support_uniformList hw
  simp [←hl]

def scalar (q t : ℕ) : Reader (ZMod q) := ⟨t,fun w => (val w : ℕ)⟩
def coins (q t : ℕ) : Reader (Coins q) := ⟨t*3,LinearSigma.unpack q t 3⟩

private theorem scalar_law (t : ℕ) : law (scalar q t)=LinearSigma.draw q t := by
  change (BitString.uniformList t).map (((↑) : ℕ → ZMod q) ∘ val) = _
  rw [←PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp];rfl

def ballot (g pk : G) (b : Bool) (width : ℕ) :
    Reader (Board G (ZMod q) q → Board G (ZMod q) q) :=
  join (scalar q width) (join (coins q width) (scalar q width) Prod.mk) fun r z s =>
    let y := encrypt g pk r b
    install s y (ElGamalBitCoins.commit g (wit r b) y z.1) (ElGamalBitCoins.response (wit r b) z.1) z.2

theorem ballot_law (g pk : G) (b : Bool) (width : ℕ) (s : Board G (ZMod q) q) :
    (law (ballot g pk b width)).map (fun f => f s)=
      step g (LinearSigma.draw q width) (LinearSigma.draws q width 3) pk b s := by
  simp only [ballot,join_law,scalar_law,show law (coins q width)=_ from LinearSigma.unpack_uniform q width 3,
    step,PMF.map_bind,PMF.map_comp,Function.comp_def]

def voters (g pk : G) (width : ℕ) : List Bool → Reader (Board G (ZMod q) q → Board G (ZMod q) q)
  | [] => ⟨0,fun _ => id⟩
  | b::bs => join (ballot g pk b width) (voters g pk width bs) (fun f h => h ∘ f)

theorem voters_law (g pk : G) (width : ℕ) (bs : List Bool) (s : Board G (ZMod q) q) :
    (law (voters g pk width bs)).map (fun f => f s)=BallotElectionBits.run g width pk bs s := by
  induction bs generalizing s with
  | nil => simp [voters,law,BallotElectionBits.run,BitString.uniformList_zero]
  | cons b bs ih =>
    rw [voters,join_law,PMF.map_bind,BallotElectionBits.run,←ballot_law,PMF.bind_map]
    apply congrArg (PMF.bind _);funext f
    simpa [PMF.map_comp,Function.comp_def] using ih (f s)

theorem length (g pk : G) (width : ℕ) (bs : List Bool) :
    (voters (q:=q) g pk width bs).bits=5*bs.length*width := by
  induction bs with
  | nil => simp [voters]
  | cons b bs ih =>
    change width+(width*3+width)+_=_
    rw [ih,List.length_cons];ring

def initialKey (q width : ℕ) (w : W) : ZMod q := val (w.take width)
def bulletin (g : G) (width : ℕ) (bs : List Bool) (s : Board G (ZMod q) q) (w : W) :=
  let pk := initialKey q width w • g
  (pk,(voters g pk width bs).eval (w.drop width) s)

theorem execute (g : G) (width : ℕ) (bs : List Bool) (s : Board G (ZMod q) q) (A : Observe G (ZMod q) q) :
    (BitString.uniformList ((1+5*bs.length)*width)).bind (fun w =>
      let result := bulletin g width bs s w
      A result.1 result.2)=BallotElectionBits.game g width s A bs := by
  rw [show (1+5*bs.length)*width=width+(5*bs.length*width) by ring,BitString.uniformList_add,PMF.bind_bind,
    BallotElectionBits.game,←scalar_law,law,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hl := BitString.length_of_mem_support_uniformList hw
  rw [PMF.bind_map]; simp only [Function.comp_apply]
  rw [←voters_law,PMF.bind_map,law,PMF.bind_map]
  simp only [length,Function.comp_def,bulletin,initialKey,scalar]
  simp [←hl]
end Foundations.BallotElectionTape

import Definitions.Def_Foundations_PRF
import Definitions.Def_Foundations_InlineRelay
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Control.Monad.Writer
import SigabaNeoStd.Machines.Prog.Lookup

/-!
# Reindexing a PRF by an encoding

Boneh–Shoup v0.6, Theorems 6.8 and 6.10, pp. 235, 239–240. Adaptive
oracle programs forward one query per source query. Both the real and the
uniform-function experiment have exactly the same acceptance law after
translation. The resource measured here is oracle calls. The concrete
bit-to-block embedding appends a one bit and pads to the next block boundary,
including a full block on an aligned input.
-/
namespace Foundations.EncodedPRF
open Cslib SigabaNeo SigabaNeo.Tape

abbrev Tree (M Y : Type) := OracleComp (fun _ : M => Y) Bool

def forward {M X Y : Type} (e : M → X) (a : Tree M Y) : Tree X Y :=
  OracleComp.interpret (m := OracleComp (fun _ : X => Y)) (fun m => OracleComp.query (spec := fun _ : X => Y) (e m)) a

def transcript {M Y : Type} (g : M → Y) (a : Tree M Y) : Bool × List M :=
  (OracleComp.interpret (m := WriterT (List M) Id)
    (fun x => WriterT.mk ((g x, [x]) : Id _)) a).run

theorem forward_trace {M X Y : Type} (e : M → X) (g : X → Y) (a : Tree M Y) :
    transcript g (forward e a) =
      ((transcript (g ∘ e) a).1, (transcript (g ∘ e) a).2.map e) := by
  induction a with
  | pure a => rfl
  | liftBind x next ih =>
    change ((transcript g (forward e (next (g (e x))))).1,
      e x :: (transcript g (forward e (next (g (e x))))).2) = _
    rw [ih]
    rfl

noncomputable def experiment {M Y : Type} (D : PMF (Tree M Y)) (F : PMF (M → Y)) : PMF Bool :=
  F.bind fun g => D.map fun a => (transcript g a).1

theorem forward_real {M X Y : Type} (e : M → X) (F : PMF (X → Y)) (D : PMF (Tree M Y)) :
    experiment (D.map (forward e)) F = experiment D (F.map fun g => g ∘ e) := by
  unfold experiment
  rw [PMF.bind_map]
  apply congrArg (PMF.bind F)
  funext g
  simp [PMF.map_comp, Function.comp_def, forward_trace]

theorem forward_ideal {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (e : M ↪ X) (D : PMF (Tree M Y)) :
    experiment (D.map (forward e)) (Probability.PMF.uniformOfFintype (X → Y)) =
      experiment D (Probability.PMF.uniformOfFintype (M → Y)) := by
  rw [forward_real]
  exact congrArg (experiment D) (Probability.PMF.uniformOfFintype_pi_map_comp_embedding e)

/-- A block-aligned word containing one through L+1 blocks. -/
abbrev Blocks (n L : ℕ) := Σ j : Fin (L+1), Fin (n*(j.val+1)) → Bool

def flatten {n L : ℕ} (v : Blocks n L) := PRF.funWord v.2

def pad (n : ℕ) (w : List Bool) :=
  Prog.padW (n * (w.length/n+1)-1) w

theorem unpad_pad {n : ℕ} (hn : 0 < n) (w : List Bool) : Prog.unpad (pad n w) = w := by
  apply Prog.unpad_padW
  have := Nat.lt_mul_div_succ w.length hn
  omega

theorem pad_len {n : ℕ} (hn : 0 < n) (w : List Bool) :
    (pad n w).length = n * (w.length/n+1) := by
  have := Nat.lt_mul_div_succ w.length hn
  simp only [pad, Prog.length_padW]
  omega

def padded {n L : ℕ} (hn : 0 < n) : Relay.WordLe (n*L) ↪ Blocks n L where
  toFun w :=
    ⟨⟨w.val.length/n, by
        have := Nat.div_le_div_right (c := n) w.property
        rw [Nat.mul_div_cancel_left _ hn] at this
        omega⟩, PRF.wordFun _ (pad n w.val)⟩
  inj' := by
    intro a b h
    have hv := congrArg (flatten (n := n) (L := L)) h
    change PRF.funWord (PRF.wordFun _ (pad n a.val)) =
      PRF.funWord (PRF.wordFun _ (pad n b.val)) at hv
    rw [← pad_len hn a.val, ← pad_len hn b.val, PRF.funWord_wordFun, PRF.funWord_wordFun] at hv
    exact Subtype.ext (by simpa [unpad_pad hn] using congrArg Prog.unpad hv)

end Foundations.EncodedPRF

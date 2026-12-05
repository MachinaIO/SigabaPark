import Definitions.Def_Foundations_ThresholdVESSProgrammedProof
import Definitions.Def_Foundations_Impl_Schnorr

/-! Noninteractive dealer proof using a salted Fiat–Shamir hash. The simulator
runs the bounded public-board tape on the sampled hash challenge. Its output
includes the programmed table used by subsequent dealers and observers. -/
namespace Foundations.ThresholdVESSSaltedROM
open SigabaNeo Cslib Cslib.Probability ROM ThresholdVESSBitPlan ThresholdVESSProgrammedProof
open ThresholdVESSFirstRound (first answer Strategy)
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
abbrev B := Board (Additive H) N k d
def statement (w b : ℕ) (bd : B (k:=k) (d:=d) H (N:=N)) :=
  encodeTuple [encodeTuple (ThresholdVESSRawWires.fields H g pk bd w b (0 : ZMod q)),
    PrimeShamirTapeSchemes.pack b x]
def challenge (q : ℕ) (y : Word) : ZMod q := (Schnorr.cval y : ℕ)

noncomputable def encoded (bd : B (k:=k) (d:=d) H (N:=N)) (w b : ℕ)
    (a : Strategy (Additive H) q N d) (ch : Word) :=
  ThresholdVESSSimLaw.output H g pk x bd w b (challenge q ch) (answer a (challenge q ch))

private theorem head_four (a b c d : Word) : head (encodeTuple [a,b,c,d])=a := by
  unfold head
  rw [show 4=[a,b,c,d].length from rfl,decodeTuple_encodeTuple]
  rfl

theorem stable (bd : B (k:=k) (d:=d) H (N:=N)) (w b : ℕ) (a : Strategy (Additive H) q N d) (ch : Word) :
    head (encoded H g pk x bd w b a ch)=head (encoded H g pk x bd w b a []) := by
  simp only [encoded,ThresholdVESSSimLaw.output,head_four]
  congr 2

noncomputable def prover (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
    (w b n : ℕ) (h : ROM.Params) (s : ROM.State) :=
  let bd := plan g pk x a r
  let code := encoded H g pk x bd w b
  real (first g pk x a r) (fun v => head (code v [])) code h n (statement H g pk x w b bd) s

noncomputable def simulator (bd : B (k:=k) (d:=d) H (N:=N)) (w b t n : ℕ) (h : ROM.Params) (s : ROM.State) :=
  sim (fun ch => (ThresholdVESSFullTape.fullTape P k d w b t x).run
    (ThresholdVESSDealerBatch.packet H g pk w b (bd,challenge q ch))) h n (statement H g pk x w b bd) s

theorem proof (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b t n : ℕ)
    (hw : 2*P≤2^w) (hp : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (h : ROM.Params) (s : ROM.State) :
    CloseTo (prover H g pk x a r w b n h s) (simulator H g pk x (plan g pk x a r) w b t n h s)
      (s.table.length*((2:ℝ≥0∞)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  let bd := plan g pk x a r
  let label := statement H g pk x w b bd
  let code := encoded H g pk x bd w b
  have hop := one (first g pk x a r) (fun v => head (code v [])) code (stable H g pk x bd w b) h n label s
  apply hop.trans
  apply CloseTo.bind_right
  intro salt _
  apply CloseTo.bind_right
  intro ch _
  have v := ThresholdVESSFirstRound.view g pk x a r (challenge q ch)
  rw [←ThresholdVESSSigma.simulation g pk x a r _ hd] at v
  have eq := congrArg (PMF.map (ThresholdVESSSimLaw.output H g pk x bd w b (challenge q ch))) v
  simp only [PMF.map_comp,Function.comp_def] at eq
  have ht := ThresholdVESSFullTape.close H g pk x bd w b t hw hp hb (challenge q ch)
  have hh := ht.symm.map (fun z => write h label salt ch z s)
  rw [←eq] at hh
  exact hh

end Foundations.ThresholdVESSSaltedROM

import Definitions.Def_Foundations_ThresholdVESSHonestSeed
import Definitions.Def_Foundations_ThresholdSetupExactBarrier

/-! An exact fair-bit clock for the ideal salted prover is impossible over
the ternary field. At a zero aggregate encryption witness its encoded link
response remains a uniform ternary nonce after the adaptive hash reply. -/
namespace Foundations.ThresholdVESSExactBarrier
open SigabaNeo Cslib Cslib.Probability.PMF ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSFirstRound ThresholdVESSProgrammedProof
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)

noncomputable def read (b : ℕ) (i : Fin N) (z : Word × ROM.State) : ZMod q :=
  ThresholdVESSSaltedChecker.coins (N:=N) (d:=d) b ((decodeTuple 2 z.1).getD 1 []) (.inr i)

private theorem project (B : Board (Additive H) N k d) (w b : ℕ) (hb : q≤2^b) (c : ZMod q)
    (V : ThresholdVESSSigma.Transcript (Additive H) q N d) :
    ThresholdVESSSaltedChecker.coins b (output H g pk x B w b c V)=scalarAt H V := by
  funext j
  unfold ThresholdVESSSaltedChecker.coins output
  rw [show 4=[_,_,_,_].length from rfl,decodeTuple_encodeTuple]
  change LinearSigma.unpack q b _ (PrimeShamirTapeSchemes.pack b _) _=_
  rw [PrimeShamirTapeSchemes.unpack_pack hb]
  simp

theorem uniform (w b n : ℕ) (hb : q≤2^b) (hd : q≤2^d) (i : Fin N) (opening : fold d (r i)=0)
    (h : ROM.Params) (st : ROM.State) (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) :
    (ThresholdVESSSaltedROM.prover H g pk x a r w b n h st).map (read (d:=d) b i)=uniformOfFintype (ZMod q) := by
  let B := plan g pk x a r
  let code := ThresholdVESSSaltedROM.encoded H g pk x B w b
  let value := fun z : Strategy (Additive H) q N d => scalarAt H (answer z 0) (.inr i)
  have flat (z) (hz : z∈(first g pk x a r).support) (salt ch : Word) (s : ROM.State) :
      read (q:=q) (d:=d) b i (reply salt (code z ch),s)=value z := by
    let c := ThresholdVESSSaltedROM.challenge q ch
    have dec : decodeTuple 2 (reply salt (code z ch))=[salt,code z ch] := decodeTuple_encodeTuple [salt,code z ch]
    simp only [read,dec,List.getD_cons_succ,List.getD_cons_zero]
    change ThresholdVESSSaltedChecker.coins b (output H g pk x B w b c (answer z c)) (.inr i)=_
    rw [project H g pk x B w b hb c,ThresholdVESSHonestAffine.response H g pk x a r z hz c]
    simp [ThresholdVESSHonestAffine.slope,opening,value]
  have outputLaw : (ThresholdVESSSaltedROM.prover H g pk x a r w b n h st).map (read (d:=d) b i)=(first g pk x a r).map value := by
    rw [ThresholdVESSSaltedROM.prover,real,PMF.map_bind,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    rw [PMF.map_bind]
    apply (Probability.PMF.bind_congr_on_support (uniformWord n) _ (fun _ => PMF.pure (value z)) ?_).trans (PMF.bind_const ..)
    intro salt hs
    have len : salt.length=n := BitString.length_of_mem_support_uniformList hs
    have ok := ThresholdVESSSaltedCompleteness.width H g pk x B w b z [] salt
    rw [len] at ok
    rw [if_pos (ok.le.trans fit),PMF.map_comp]
    have eq : (read (d:=d) b i ∘ fun y : Word × ROM.State => (reply salt (code z y.1),y.2))=fun _ => value z :=
      funext (fun y => flat z hz salt y.1 y.2)
    rw [eq]
    exact PMF.map_const ..
  rw [outputLaw]
  let pick := fun V : ThresholdVESSSigma.Transcript (Additive H) q N d => scalarAt H V (.inr i)
  change (first g pk x a r).map (pick ∘ fun z => answer z 0)=_
  rw [←PMF.map_comp,ThresholdVESSFirstRound.view,←ThresholdVESSSigma.simulation _ _ _ _ _ _ hd,←ThresholdVESSSimPrecision.ideal H g pk x B 0,PMF.map_comp]
  change (uniformOfFintype (Fin (count (Coin N d)) → ZMod q)).map (fun f => f (idx (Coin N d) (.inr i)))=_
  rw [←pi_uniformOfFintype,pi_map_eval]

theorem impossible {P N k d : ℕ} [NeZero P] (H : Subgroup (ZMod P)ˣ) [Module (ZMod 3) (Additive H)] [Fintype (Additive H)]
    (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod 3) (a : Fin k → ZMod 3) (r : Fin N → Fin d → ZMod 3)
    (w b n : ℕ) (hb : 3≤2^b) (hd : 3≤2^d) (i : Fin N) (opening : fold d (r i)=0) (h : ROM.Params) (st : ROM.State)
    (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) (M : Machine) (input : Word) (decode : Word → Word × ROM.State) :
    (M.run input).map decode≠ThresholdVESSSaltedROM.prover H g pk x a r w b n h st := by
  intro equal
  let f := read (q:=3) (d:=d) b i
  have eq := congrArg (PMF.map f) equal
  rw [PMF.map_comp,uniform H g pk x a r w b n hb hd i opening h st fit] at eq
  let e := (ZMod.finEquiv 3).toEquiv.symm
  have mod := congrArg (PMF.map e) eq
  rw [PMF.map_comp,uniformOfFintype_map_equiv e] at mod
  exact (LinearSigma.finite_clock_obstruction M input _).1 mod
end Foundations.ThresholdVESSExactBarrier

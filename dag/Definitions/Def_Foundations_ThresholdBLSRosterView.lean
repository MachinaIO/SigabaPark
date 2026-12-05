import Definitions.Def_Foundations_ThresholdBLSVictimRows
import Definitions.Def_Foundations_ThresholdBLSRosterRuntime
import Definitions.Def_Foundations_ThresholdBLSAccountWin

/-! On a valid source selection the single physical installer puts the challenge at exactly the victim and exposes only nonvictim scalar keys. -/
namespace Foundations.ThresholdBLSRosterView
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSSource ThresholdBLSRosterRuntime
open ThresholdBLSTwistPorts (pointSize point_len)
variable (P : Certified.Params) {N : ℕ} (c : Choice) (v : Fin c.n) (hn : c.n≤N)
def keys (a : F P) (r : Fin N → F P) (i : Fin c.n) := if i=v then a else r (Fin.castLE hn i)

theorem framed (xs : List W) : (xs.map MultiTapeTM.frame).flatten=encodeTuple xs := by
  induction xs <;> simp_all [encodeTuple_nil,encodeTuple_cons]

theorem record_eq (a : F P) (r : Fin N → F P) (size : c.bits.length=c.n) (pick : ThresholdBLSAccountSource.victim c=some v) :
    record P N c (P.val.g2 a.val) r=ThresholdBLSAccountWin.record P (keys P c v hn a r) v
      (ThresholdBLSAccountSource.view P c (fun i => P.val.g2 (keys P c v hn a r i).val)
        (ThresholdBLSFraming.leak P v (keys P c v hn a r))) := by
  let b := fun i : Fin c.n => decide (i=v)
  have hb : c.bits=List.ofFn b := ThresholdBLSVictimRows.victim pick size
  have whole (f : Fin N → W) : (List.ofFn fun i => MultiTapeTM.frame (f i)).flatten=encodeTuple (List.ofFn f) := by
    simpa [List.map_ofFn,Function.comp_def] using framed (List.ofFn f)
  have sig (f : Fin c.n → W) : (List.ofFn fun i => MultiTapeTM.frame (f i)).flatten=encodeTuple (List.ofFn f) := by
    simpa [List.map_ofFn,Function.comp_def] using framed (List.ofFn f)
  have w := ThresholdBLSVictimRows.rows hn (ThresholdBLSSetupMatrix.wordWidth P) (zeroWide P) b
    (fun i => toBits (ThresholdBLSSetupMatrix.wordWidth P) (r i).val) (by intro i;simp)
  have p := ThresholdBLSVictimRows.rows hn (2*pointSize P+1) (MultiTapeTM.frame (P.val.g2 a.val)) b
    (fun i => MultiTapeTM.frame (P.val.g2 (r i).val)) (by intro i;rw [MultiTapeTM.length_frame];exact congrArg (fun z => 2*z+1) (point_len ..))
  have n := ThresholdBLSVictimRows.rows hn (2*k P+1) (MultiTapeTM.frame (bits P 0)) b
    (fun i => MultiTapeTM.frame (bits P (r i))) (by intro i;simp [bits])
  rw [whole] at p n
  have keypub (i : Fin c.n) : (if b i then MultiTapeTM.frame (P.val.g2 a.val) else MultiTapeTM.frame (P.val.g2 (r (Fin.castLE hn i)).val))=
      MultiTapeTM.frame (P.val.g2 (keys P c v hn a r i).val) := by by_cases h : i=v <;> simp [b,keys,h]
  have keysec (i : Fin c.n) : (if b i then MultiTapeTM.frame (bits P 0) else MultiTapeTM.frame (bits P (r (Fin.castLE hn i))))=
      MultiTapeTM.frame (bits P (ThresholdBLSFraming.leak P v (keys P c v hn a r) i)) := by by_cases h : i=v <;> simp [b,keys,h,ThresholdBLSFraming.leak]
  have known (i : Fin c.n) : (if b i then zeroWide P else toBits (ThresholdBLSSetupMatrix.wordWidth P) (r (Fin.castLE hn i)).val)=
      toBits (ThresholdBLSSetupMatrix.wordWidth P) (ThresholdBLSFraming.leak P v (keys P c v hn a r) i).val := by
    by_cases h : i=v <;> simp [b,keys,h,ThresholdBLSFraming.leak,zeroWide]
  simp_rw [keypub] at p
  simp_rw [keysec] at n
  simp_rw [known] at w
  rw [sig] at p n
  simp only [record,ThresholdBLSAccountWin.record,ThresholdBLSAccountSource.view,hb,ThresholdBLSRosterDraw.wide,
    ThresholdBLSRosterDraw.pub,ThresholdBLSRosterDraw.narrow,PrimeShamirTapeSchemes.pack,SubsetSumVerifyTape.weights]
  have zw : (zeroWide P).length=ThresholdBLSSetupMatrix.wordWidth P := by simp [zeroWide]
  have zn : zeroNarrow P=MultiTapeTM.frame (bits P 0) := by simp [zeroNarrow,encodeTuple_cons,encodeTuple_nil]
  have pk : encodeTuple [P.val.g2 a.val]=MultiTapeTM.frame (P.val.g2 a.val) := by simp [encodeTuple_cons,encodeTuple_nil]
  rw [zw,w,zn,MultiTapeTM.length_frame,show (bits P 0).length=k P from length_toBits ..,n,pk,p,ThresholdBLSAccountSetup.widths]
  rfl

end Foundations.ThresholdBLSRosterView

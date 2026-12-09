import Definitions.Def_Foundations_RSAFDHDynamicRecovery
import Definitions.Def_Foundations_RSARevealSamplePost

/-! # On-demand native sampling of one RSA-FDH programming row
The modulus and challenge are supplied at runtime. A successful bounded
retry returns the programmed image and the very same hidden blinder used to
produce it. The row is independent of the number of possible messages. -/
namespace Foundations.RSAFDHLiveRow
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot
abbrev W := List Bool
def arg (w : ℕ) (mark : Bool) := tuple [.reg 0,.reg 2,if mark then .reg 1 else .literal (toBits w 1)]
noncomputable def image (w e : ℕ) : Stage :=
  ⟨RSARevealImageTape.machine w e,_,RSARevealImageTape.cost ..⟩
noncomputable def post (w e : ℕ) (mark : Bool) :=
  save [w,w,w] (arg w mark) (image w e)
noncomputable def machine (w e b T : ℕ) (mark : Bool) :=
  RSARevealSamplePost.sample (post w e mark).M w e b T [mark]
def row (w e n y : ℕ) (mark : Bool) (r : W) :=
  if r=[] then [] else encodeTuple [encodeTuple [toBits w ((if mark then y else 1)*(val r)^e%n)],toBits w n,toBits w y,r]

theorem emitted (w e n y : ℕ) (mark : Bool) (r : W) (hn : 1<n) (hw : n<2^w)
    (hy : y<n) (hr : r.length=w) (fit : val r<n) :
    (post w e mark).M.run (encodeTuple [toBits w n,toBits w y,r])=
      PMF.pure (encodeTuple [encodeTuple [toBits w ((if mark then y else 1)*(val r)^e%n)],toBits w n,toBits w y,r]) := by
  have canon : toBits w (val r)=r := by rw [←hr];exact toBits_val _
  apply save_run _ _ _ _ _ (by simp [hr])
  have eq : eval id (encodeTuple [toBits w n,toBits w y,r]) [toBits w n,toBits w y,r] (arg w mark)=
      RSARevealImageTape.input w n (val r) (if mark then y else 1) := by
    cases mark <;> simp [arg,eval,RSARevealImageTape.input,canon]
  rw [eq]
  exact RSARevealImageTape.compute w e n (val r) _ hn hw fit (by split <;> assumption)

theorem run (w e b T n y : ℕ) (mark : Bool) (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    (machine w e b T mark).run (RSABlinderTrial.input w n y)=
      ((RSARevealRetryMachine.machine w e b T).run (RSARevealTableMachine.argWord w n y mark)).map (row w e n y mark) := by
  rw [machine,RSARevealSamplePost.sampling _ _ _ _ _ _ _ _ hn hw hy hb]
  simp only [List.map_cons,List.map_nil,RevocationTree.Batch.allCalls,PMF.pure_map,PMF.bind_map,
    PMF.pure_bind,PMF.bind_bind,Function.comp_apply]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have valid := RSARevealSampledDriver.accepted w e b T n (if mark then y else 1) hn hw (by split <;> assumption) hb r hr
  by_cases empty : r=[]
  · simp [empty,row]
  · obtain ⟨len,fit⟩ := valid.resolve_left empty
    simp [empty,row,emitted w e n y mark r hn hw hy len fit]
end Foundations.RSAFDHLiveRow

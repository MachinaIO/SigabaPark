import Definitions.Def_Foundations_ThresholdRSAReplies

/-! Full-residue auxiliary reply port of Exercise 22.9(c). The preimage
is available to the simulator from its own encryption coins. A tape gcd
selects between all six unit powers and the constant nonunit response.
The factorization and private RSA exponent never enter the program. -/
namespace Foundations.ThresholdRSAAllReplies
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashWires RSAHashStages ThresholdRSAReplies
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]

def raw (w e : ℕ) (c x : ZMod n) (k : ℤ × ℤ) :=
  [toBits w n,toBits w c.val,[decide (k.1<0)],toBits e k.1.natAbs,[decide (k.2<0)],toBits e k.2.natAbs,toBits w x.val]

def prearg (rp : RSA.Params) := tuple [.literal (unary rp.primeBits),.literal (toBits rp.e.size rp.e),.reg 0,.reg 6]
def after (w e : ℕ) := RSAUnitRescue.ks w ++ inputWidths w e
def result (w : ℕ) (z : ThresholdRSAThree.Shares n) :=
  encodeTuple (jobs.map fun jb => word w (if jb.2 then (z jb.1).2 else (z jb.1).1))
def ones (w : ℕ) := encodeTuple (List.replicate 6 (toBits w 1))

noncomputable def preparation (rp : RSA.Params) (e : ℕ) :=
  let w := 2*rp.primeBits
  let ks := inputWidths w e
  ShamirRoot.seq (save ks (prearg rp) (RSAUnitPrepare.prepare rp))
    (route (bytes (RSAUnitRescue.ks w)::ks) (.cat (.reg 0) (tuple ((List.range 7).map fun j => .reg (j+1)))))

noncomputable def unitBranch (w e : ℕ) (i : Fin 3) :=
  ShamirRoot.seq (route (after w e) (tuple ((List.range 7).map fun j => .reg (j+4)))) (collect w e i 0 jobs)

noncomputable def algorithm (rp : RSA.Params) (e : ℕ) (i : Fin 3) :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (preparation rp e) (branch (bytes (after w e)) (unitBranch w e i)
    (route (after w e) (.literal (ones w))))

theorem run (rp : RSA.Params) (e : ℕ) (i : Fin 3) (k : ℤ × ℤ) (x : ZMod n)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    let w := 2*rp.primeBits
    (algorithm rp e i).M.run (encodeTuple (raw w e (x^rp.e) x k)) =
      PMF.pure (result w (ThresholdRSAThreeResidues.simulateAll i k (x^rp.e) x)) := by
  classical
  intro w
  let c := x^rp.e
  let rs := raw w e c x k
  let flag := decide (x.val.gcd n<2)
  let vs := RSAUnitRescue.ws w (x.val.gcd n) n x.val flag
  have l : rs.map List.length=inputWidths w e := by simp [rs,raw,inputWidths]
  have vl : vs.map List.length=RSAUnitRescue.ks w := RSAUnitRescue.lens ..
  have l' : (vs++rs).map List.length=after w e := by simp [vl,l,after]
  have prep := RSAUnitPrepare.prefix_run rp n x.val hw hn x.val_lt
  have pa : (RSAUnitPrepare.prepare rp).M.run (eval id (encodeTuple rs) rs (prearg rp))=PMF.pure (encodeTuple vs) := by
    simpa [eval_tuple,eval,prearg,rs,raw,RSA.rsaWord,RSA.paramsWords,RSATDF.MachCommon.natWord_eq_toBits,vs,w,flag] using prep
  have saveLaw := save_run _ _ _ _ _ l pa
  have sle : (encodeTuple vs::rs).map List.length=bytes (RSAUnitRescue.ks w)::inputWidths w e := by simp [enc_len,vl,l]
  have ready := route_run _ (.cat (.reg 0) (tuple ((List.range 7).map fun j => .reg (j+1)))) _ sle
  have er : eval id (encodeTuple (encodeTuple vs::rs)) (encodeTuple vs::rs)
      (.cat (.reg 0) (tuple ((List.range 7).map fun j => .reg (j+1)))) = encodeTuple (vs++rs) := by
    change encodeTuple vs ++ encodeTuple rs = _
    simp [vs,RSAUnitRescue.ws,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [er] at ready
  have ef : flag=true ↔ IsUnit x := by
    have h := Nat.gcd_pos_of_pos_right x.val (show 0<n by omega)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    change decide (x.val.gcd n<2)=true ↔ x.val.gcd n=1
    rw [decide_eq_true_eq];omega
  change (algorithm rp e i).M.run (encodeTuple rs)=_
  rw [algorithm,followed _ _ _ _ (show (preparation rp e).M.run (encodeTuple rs)=PMF.pure (encodeTuple (vs++rs)) by
    rw [preparation,followed _ _ _ _ saveLaw];exact ready)]
  rw [branch_run _ _ _ _ (by rw [enc_len,l'])]
  have f : hd (encodeTuple (vs++rs)).tail=flag := RSAHashSort.bit_tuple ..
  rw [f]
  by_cases hx : IsUnit x
  · rw [if_pos (ef.mpr hx)]
    have r := route_run _ (tuple ((List.range 7).map fun j => .reg (j+4))) _ l'
    change (route _ _).M.run _=PMF.pure (encodeTuple rs) at r
    rw [unitBranch,followed _ _ _ _ r]
    let hc : IsUnit c := hx.pow _
    have wf : rs=wiresIn w e hc.unit hx.unit k := by simp [rs,raw,wiresIn,ThresholdRSAResponsePort.fields,word,hc.unit_spec,hx.unit_spec]
    rw [wf,full w e hw hn i _ _ k hk]
    simp [ThresholdRSAThreeResidues.simulateAll,show IsUnit (x^rp.e) from hc,hx,result,value,c]
    rfl
  · rw [if_neg (fun h => hx (ef.mp h)),route_run _ _ _ l']
    have hc : ¬IsUnit (x^rp.e) := fun h => hx ((isUnit_pow_iff he).mp h)
    simp [eval,ThresholdRSAThreeResidues.simulateAll,hc,result,jobs,ones,word,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]
    rfl

/-- A uniform bound over the three corruption choices; every summand is the
fixed composition of the routing, gcd, and six signed power stage budgets. -/
noncomputable def budget (rp : RSA.Params) (e : ℕ) := ∑ i : Fin 3,(algorithm rp e i).bound

theorem cost (rp : RSA.Params) (e : ℕ) (i : Fin 3) : (algorithm rp e i).M.cost ≤ budget rp e :=
  (algorithm rp e i).cost.trans (Finset.single_le_sum (f:=fun i => (algorithm rp e i).bound)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end Foundations.ThresholdRSAAllReplies

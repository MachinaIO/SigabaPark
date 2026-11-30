import Definitions.Def_Foundations_ThresholdRSAUnitTape
import Definitions.Def_Foundations_RSAUnitPrepare
import Definitions.Def_Foundations_ThresholdRSAThreeResidues

/-! Exercise 22.9(c). Recovery over the entire RSA residue space. The public
modulus and ciphertext enter the machine together with both servers' partial
responses. A gcd separates the unit, zero and proper-factor cases. -/
namespace Foundations.ThresholdRSAResidueTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot RSATDF ThresholdRSAUnitTape

def widths (w : ℕ) := [w,w,w,w,w,w]
def arg (rp : RSA.Params) := tuple [.literal (unary rp.primeBits),.literal (toBits rp.e.size rp.e),.reg 0,.reg 1]
def partials (start : ℕ) := tuple [.reg start,.reg (start+1),.reg (start+2),.reg (start+3)]
def after (w : ℕ) := RSAUnitRescue.ks w ++ [w,w,w,w]
def prepWidth (w : ℕ) := bytes (RSAUnitRescue.ks w)

noncomputable def prefixS (rp : RSA.Params) : Stage :=
  let w := 2*rp.primeBits
  ShamirRoot.seq (save (widths w) (arg rp) (RSAUnitPrepare.prepare rp))
    (route (prepWidth w :: widths w) (.cat (.reg 0) (partials 3)))

noncomputable def unitS (w n : ℕ) (i j : Fin 3) : Stage :=
  ShamirRoot.seq (route (after w) (partials 4)) (ShamirRoot.seq
    ⟨ThresholdRSAUnitTape.combine w n i j,ThresholdRSAUnitTape.budget w,ThresholdRSAUnitTape.cost ..⟩ (unbox w))
noncomputable def nonunitS (rp : RSA.Params) : Stage :=
  ShamirRoot.seq (route (after (2*rp.primeBits)) (partials 0)) (RSAUnitRescue.fallback rp ∅)
noncomputable def algorithm (rp : RSA.Params) (n : ℕ) (i j : Fin 3) : Stage :=
  ShamirRoot.seq (prefixS rp) (branch (bytes (after (2*rp.primeBits))) (unitS (2*rp.primeBits) n i j) (nonunitS rp))

/-- Fixed composition of the preparation, Euclidean and signed-power bounds.
The selector uses the same stage budgets at every public modulus and index. -/
noncomputable def overhead (rp : RSA.Params) :=
  let w := 2*rp.primeBits
  let N := bytes (after w)
  let u := 500000*(route (after w) (partials 4)).bound*(500000*ThresholdRSAUnitTape.budget w*(unbox w).bound)
  let v := (nonunitS rp).bound
  let m := 4*(N+u+v+2)
  500000*(prefixS rp).bound*(500000*(routeN N [] (tuple [.input,.input])).bound*
    (500000*(Carry.onFirstFactor m*u)*(500000*(swap m).bound*(500000*(Carry.onFirstFactor m*v)*(pick m).bound))))

theorem cost (rp : RSA.Params) (n : ℕ) (i j : Fin 3) : (algorithm rp n i j).M.cost ≤ overhead rp := by
  exact (algorithm rp n i j).cost

variable {n : ℕ} [NeZero n]
def fields (w : ℕ) (x y : (ZMod n)ˣ × (ZMod n)ˣ) := [word w x.1,word w x.2,word w y.1,word w y.2]
def input (w : ℕ) (ct : ℕ) (x y : (ZMod n)ˣ × (ZMod n)ˣ) :=
  encodeTuple (toBits w n :: toBits w ct :: fields w x y)

theorem prefix_law (rp : RSA.Params) (ct : ℕ) (x y : (ZMod n)ˣ × (ZMod n)ˣ)
    (hn : n<2^(2*rp.primeBits)) (h1 : 1<n) (hc : ct<n) :
    let w := 2*rp.primeBits
    let g := ct.gcd n
    (prefixS rp).M.run (input w ct x y) =
      PMF.pure (encodeTuple (RSAUnitRescue.ws w g n ct (decide (g<2)) ++ fields w x y)) := by
  dsimp only
  let w := 2*rp.primeBits
  let f := fields w x y
  let ws := toBits w n::toBits w ct::f
  let out := RSAUnitRescue.ws w (ct.gcd n) n ct (decide (ct.gcd n<2))
  have hl : ws.map List.length=widths w := by simp [ws,f,fields,widths,word]
  have hp := RSAUnitPrepare.prefix_run rp n ct hn h1 hc
  have hz : (RSAUnitPrepare.prepare rp).M.run (eval id (encodeTuple ws) ws (arg rp)) = PMF.pure (encodeTuple out) := by
    simpa [eval_tuple,eval,arg,ws,RSA.rsaWord,RSA.paramsWords,MachCommon.natWord_eq_toBits,out,w] using hp
  have hO : (encodeTuple out).length=prepWidth w := by rw [enc_len,RSAUnitRescue.lens]; rfl
  have h := save_run _ _ _ ws _ hl hz
  rw [prefixS,show input w ct x y=encodeTuple ws by rfl,followed _ _ _ _ h]
  have hr := route_run (prepWidth w::widths w) (.cat (.reg 0) (partials 3)) (encodeTuple out::ws) (by simp [hO,hl])
  rw [hr]
  simp [partials,eval,ws,f,fields,out,RSAUnitRescue.ws,w,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

theorem law (rp : RSA.Params) (p q a : ℕ) (hn : n=p*q) (ha : RSA.Admissible rp)
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : a<n) (i j : Fin 3)
    (x y : (ZMod n)ˣ × (ZMod n)ˣ) :
    let w := 2*rp.primeBits
    let ct := a^rp.e%n
    (algorithm rp n i j).M.run (input w ct x y) =
      PMF.pure (toBits w (if ct.Coprime n then (ThresholdRSAThree.combine i j x y : ZMod n).val else a)) := by
  dsimp only
  let w := 2*rp.primeBits
  let ct := a^rp.e%n
  let b := decide (ct.gcd n<2)
  let vs := RSAUnitRescue.ws w (ct.gcd n) n ct b
  let fs := fields w x y
  obtain ⟨hp,hq,_,_,hnw⟩ := MachAssembly.primePairs_facts hpq
  have h1 : 1<n := by rw [hn];nlinarith [hp.two_le,hq.two_le]
  have hw : n<2^w := hn ▸ hnw
  have hc : ct<n := Nat.mod_lt _ (by omega)
  have hl : (vs++fs).map List.length=after w := by simp [vs,fs,fields,word,after,RSAUnitRescue.lens]
  have fl : b=true ↔ ct.Coprime n := by
    change decide (ct.gcd n<2)=true ↔ ct.gcd n=1
    have := Nat.gcd_pos_of_pos_right ct (by omega : 0<n)
    rw [decide_eq_true_eq];omega
  rw [algorithm,followed _ _ _ _ (prefix_law rp ct x y hw h1 hc),branch_run _ _ _ _ (by rw [enc_len]; exact congrArg bytes hl)]
  change (if hd (encodeTuple (vs++fs)).tail then unitS w n i j else nonunitS rp).M.run _=_
  have flag : hd (encodeTuple (vs++fs)).tail=b := RSAHashSort.bit_tuple .. 
  rw [flag]
  by_cases hu : ct.Coprime n
  · rw [if_pos (fl.mpr hu),if_pos hu]
    have hr := route_run (after w) (partials 4) (vs++fs) hl
    have er : eval id (encodeTuple (vs++fs)) (vs++fs) (partials 4)=ThresholdRSAUnitTape.input w x y := by
      simp [partials,eval,vs,RSAUnitRescue.ws,fs,fields,ThresholdRSAUnitTape.input]
    rw [er] at hr
    rw [unitS,followed _ _ _ _ hr,followed _ _ _ _ (combine_law hw h1 i j x y)]
    exact AccumulatorBinding.unbox_run ..
  · rw [if_neg (fun h => hu (fl.mp h)),if_neg hu]
    have hr := route_run (after w) (partials 0) (vs++fs) hl
    have er : eval id (encodeTuple (vs++fs)) (vs++fs) (partials 0)=encodeTuple vs := by
      simp [partials,eval,vs,RSAUnitRescue.ws]
    rw [er] at hr
    rw [nonunitS,followed _ _ _ _ hr]
    let bs := Finset.range (2^rp.primeBits)
    have hb (z : ℕ) (hz : z∈bs) : z<2^(2*rp.primeBits) := (Finset.mem_range.mp hz).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hr := RSAUnitRescue.law rp bs p q a ha (RSAUnitPrepare.all_bases _) hb hpq (hn ▸ hx)
    have hr' : (RSAUnitRescue.fallback rp bs).M.run (encodeTuple vs)=PMF.pure (toBits w (if b then 0 else a)) := by
      simpa only [vs,w,b,ct,hn] using hr
    rw [if_neg (fun h => hu (fl.mp h))] at hr'
    exact hr'

theorem honest (rp : RSA.Params) (p q : ℕ) (hn : n=p*q) (ha : RSA.Admissible rp)
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (a : ZMod n) (i j : Fin 3) (hij : i≠j) (u v : ℤ) :
    let w := 2*rp.primeBits
    let ct := a^rp.e
    let sk := ThresholdRSAThree.keys (ThresholdRSAThreeResidues.inverseExp p q rp.e) u v
    (algorithm rp n i j).M.run (input w ct.val (ThresholdRSAThreeResidues.respond ct (sk i))
      (ThresholdRSAThreeResidues.respond ct (sk j)))=PMF.pure (toBits w a.val) := by
  dsimp only
  obtain ⟨hp,hq,hd,_,_⟩ := MachAssembly.primePairs_facts hpq
  have hh := hpq
  simp only [RSA.primePairs,RSA.goodPrimes,Finset.mem_filter,Finset.mem_product] at hh
  have ⟨_,hkey⟩ := ThresholdRSAThreeResidues.key_law p q rp.e hp hq hd (hh.1.1.2.2.mul_right hh.1.2.2.2) hn
  have hv : (a^rp.e).val=a.val^rp.e%n := by
    rw [← ZMod.val_natCast n,Nat.cast_pow,ZMod.natCast_zmod_val]
  have hl := law rp p q a.val hn ha hpq a.val_lt i j
    (ThresholdRSAThreeResidues.respond (a^rp.e) (ThresholdRSAThree.keys (ThresholdRSAThreeResidues.inverseExp p q rp.e) u v i))
    (ThresholdRSAThreeResidues.respond (a^rp.e) (ThresholdRSAThree.keys (ThresholdRSAThreeResidues.inverseExp p q rp.e) u v j))
  simp only [← hv] at hl
  rw [hl]
  split
  · rename_i hc
    have hu : IsUnit (a^rp.e) := by
      rw [← ZMod.natCast_zmod_val (a^rp.e),ZMod.isUnit_iff_coprime]; exact hc
    simp only [ThresholdRSAThreeResidues.respond,dif_pos hu,ThresholdRSAThree.recover _ _ _ _ i j hij]
    have he : ((hu.unit^(ThresholdRSAThreeResidues.inverseExp p q rp.e : ℕ) : (ZMod n)ˣ) : ZMod n)=a := by
      simpa [Units.val_pow_eq_pow_val,hu.unit_spec] using hkey a
    simpa only [zpow_natCast,he]
  · rfl

end Foundations.ThresholdRSAResidueTape

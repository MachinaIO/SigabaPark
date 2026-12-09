import Definitions.Def_Foundations_GQChecked
import Definitions.Def_Foundations_GQExtractCost

/-! # Extracting from the bytes accepted by the checked GQ verifier

The extractor reads two consecutive verification packets. The forking
conditions require the same public key and commitment and distinct
challenges; all other typing facts follow from actual machine acceptance. -/
namespace Foundations.GQCheckedFork
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib GQTape GQChecked
open RSAHashWires RSAHashStages ShamirRoot

noncomputable def value (x : Wd) (j : ℕ) := val ((decodeTuple 4 x)[j]?.getD [])
def inputSizes (W : ℕ) := sizes W ++ sizes W
def takeFork (W n : ℕ) := tuple [.literal (toBits W n),.reg 0,.reg 2,.reg 3,.reg 6,.reg 7]
noncomputable def recover (W n e : ℕ) := seq (route (inputSizes W) (takeFork W n)) (GQExtract.extractor W W e)

theorem values (W a t c z : ℕ) (ha : a<2^W) (ht : t<2^W) (hc : c<2^W) (hz : z<2^W) :
    let x := packet W a t c z
    value x 0=a ∧ value x 1=t ∧ value x 2=c ∧ value x 3=z := by
  have h := decodeTuple_encodeTuple [toBits W a,toBits W t,toBits W c,toBits W z]
  change decodeTuple 4 (packet W a t c z)=_ at h
  simp [value,h,ModArith.toBits_lt_val ha,ModArith.toBits_lt_val ht,ModArith.toBits_lt_val hc,ModArith.toBits_lt_val hz]

theorem accepted (W n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) (he : e<2^W) (x : Wd)
    (ok : (validator W n e).run x=PMF.pure (encodeTuple [[true]])) :
    ∃ a t c z : ℕ, a<2^W ∧ t<2^W ∧ c<2^W ∧ z<2^W ∧ x=packet W a t c z ∧ Valid n e a t c z := by
  classical
  rw [run_validator W n e hn hw he] at ok
  have hx : stated W n e x := by
    by_contra h
    simp [h] at ok
    have s := congrArg PMF.support ok
    exact (by decide : encodeTuple [[false]]≠encodeTuple [[true]]) (by simpa [PMF.support_pure] using s)
  obtain ⟨a,t,c,z,ha,ht,hc,hz,rfl⟩ := limbs W x hx.1
  obtain ⟨p,q,r,s⟩ := values W a t c z ha ht hc hz
  refine ⟨a,t,c,z,ha,ht,hc,hz,rfl,?_⟩
  have body := hx.2
  change Valid n e (value _ 0) (value _ 1) (value _ 2) (value _ 3) at body
  simpa only [p,q,r,s] using body

theorem fork (W n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) (he : e<2^W) (hp : e.Prime)
    (x y : Wd) (okx : (validator W n e).run x=PMF.pure (encodeTuple [[true]]))
    (oky : (validator W n e).run y=PMF.pure (encodeTuple [[true]]))
    (key : value x 0=value y 0) (commitment : value x 1=value y 1) (diff : value x 2≠value y 2) :
    ∃ u : U n, ((u:ZMod n)^e)=(value x 0 : ZMod n) ∧
      (recover W n e).M.run (x++y)=PMF.pure (word W u) := by
  obtain ⟨a,t,c,z,ha,ht,hc,hz,rfl,h⟩ := accepted W n e hn hw he x okx
  obtain ⟨a',t',d,q,ha',ht',hd,hq,rfl,h'⟩ := accepted W n e hn hw he y oky
  obtain ⟨v0,v1,v2,v3⟩ := values W a t c z ha ht hc hz
  obtain ⟨s0,s1,s2,s3⟩ := values W a' t' d q ha' ht' hd hq
  rw [v0,s0] at key
  rw [v1,s1] at commitment
  subst a' t'
  rw [v2,s2] at diff
  let lift (v : ℕ) (h : UnitRep v n) := ZMod.unitOfCoprime v h.2
  have wr (v : ℕ) (h : UnitRep v n) : word W (lift v h)=toBits W v := by
    simp [lift,word,RSAHashBridge.encodeUnit,ZMod.val_natCast_of_lt h.1]
  have wpos : 0<W := by cases W <;> simp_all
  obtain ⟨u,hu,run⟩ := GQExtract.extract_run W W e (lift a h.1) (lift t h.2.1) (lift z h.2.2.1)
    (lift q h'.2.2.1) ⟨c,h.2.2.2.1⟩ ⟨d,h'.2.2.2.1⟩ hn hw wpos hp hc hd (fun eq => diff (congrArg Fin.val eq))
    (Units.ext h.2.2.2.2) (Units.ext h'.2.2.2.2)
  simp only [wr] at run
  refine ⟨u,?_,?_⟩
  · rw [v0];exact congrArg (fun k : U n => (k:ZMod n)) hu
  · let ws := [toBits W a,toBits W t,toBits W c,toBits W z,toBits W a,toBits W t,toBits W d,toBits W q]
    have rt := route_run (inputSizes W) (takeFork W n) ws (by simp [ws,inputSizes,sizes])
    have entry : packet W a t c z ++ packet W a t d q = encodeTuple ws := by
      simp [ws,packet,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    rw [entry,recover,followed _ _ _ _ rt]
    simpa [takeFork,eval,ws] using run

set_option maxHeartbeats 1200000 in
/-- Cost of the entire two-packet machine, including its input router. -/
theorem uniform : ∃ K d : ℕ, ∀ W n e, (recover W n e).M.cost ≤ K*(W+e.size+1)^d := by
  let scale := fun i : ℕ × ℕ × ℕ => i.1+i.2.2.size
  have hw : MerkleBounds.Poly scale Prod.fst := MerkleBounds.linear (fun i => by unfold scale;omega)
  have rt : MerkleBounds.Poly scale (fun i => (route (inputSizes i.1) (takeFork i.1 i.2.1)).bound) := by
    apply GQCost.rt _ _ <;> simp only [bytes,width,inputSizes,sizes,takeFork,tuple,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul
  obtain ⟨C,d,h⟩ := GQExtractCost.uniform
  have ext : MerkleBounds.Poly scale (fun i => (GQExtract.extractor i.1 i.1 i.2.2).M.cost) := by
    refine ⟨C*2^d,d,fun i => (h i.1 i.1 i.2.2).trans ?_⟩
    rw [Nat.mul_assoc C,←Nat.mul_pow]
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    unfold scale;omega
  have hc : MerkleBounds.Poly scale (fun i => (route (inputSizes i.1) (takeFork i.1 i.2.1)).M.cost) :=
    rt.of_le (fun i => (route (inputSizes i.1) (takeFork i.1 i.2.1)).cost)
  have hall : MerkleBounds.Poly scale (fun i => (recover i.1 i.2.1 i.2.2).M.cost) :=
    (((MerkleBounds.const 500000).mul hc).mul ext).of_le (fun i =>
      Machine.cost_andThenLin_le_mul (route (inputSizes i.1) (takeFork i.1 i.2.1)).M (GQExtract.extractor i.1 i.1 i.2.2).M)
  obtain ⟨K,d,h⟩ := hall
  exact ⟨K,d,fun W n e => h (W,n,e)⟩

end Foundations.GQCheckedFork

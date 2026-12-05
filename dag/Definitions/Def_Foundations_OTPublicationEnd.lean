import Definitions.Def_Foundations_OTPublicationLayout
import Definitions.Def_Foundations_AdaptiveOTUnopened

/-! Transfer the independent-key encryption bound to the serialized published
database by a bounded change of field order. -/
namespace Foundations.OTPublication
open SigabaNeo Cslib AdaptiveOTSessions Turing MultiTapeTM

def orderSize (n k T : ℕ) := 2*T+1+sideBound n k T

theorem ideal_decision {n : ℕ} (p : Cipher.Params) (I : Impl AE.sig) (m : W)
    (ms : Fin n → W) (A : Machine) :
    ((reorder (orderSize n p.keyLen (I.machine AE.Alg.enc).time) (n*(2*p.keyLen+1))).andThenLin A).acceptProb
      (exposed p I m ms) =
    A.acceptProb (distribution p I (items (Fin.cons m ms)) (disclosed n) (uniformWord ((n+1)*p.keyLen))) := by
  rw [uniform_database]
  unfold Machine.acceptProb exposed
  simp only [PMF.bind_bind]
  congr 2
  apply Probability.PMF.bind_congr_on_support
  intro ks hk
  simp only [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro cs hc
  let pre := encodeTuple (List.ofFn fun i : Fin n => ks i.succ)
  let rest := encodeTuple (List.ofFn fun i : Fin n => cs i.succ)
  have keyLen (i : Fin (n+1)) := BitString.length_of_mem_support_uniformList (draw_support _ _ ks hk i)
  have ctLen (i : Fin (n+1)) := ElGamalR.length_out1_le I AE.Alg.enc _ _ _ (draw_support _ _ cs hc i)
  have klen : pre.length=n*(2*p.keyLen+1) := by
    simp [pre,ElGamalR.length_encodeTuple,List.map_ofFn,List.sum_ofFn,Function.comp_def,keyLen]
  have rlen : rest.length ≤ n*(2*(I.machine AE.Alg.enc).time+1) := by
    simp only [rest,ElGamalR.length_encodeTuple,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin n, (2*(I.machine AE.Alg.enc).time+1) :=
        Finset.sum_le_sum fun i _ => by
          change 2*(cs i.succ).length+1 ≤ _
          gcongr; exact ctLen i.succ
      _ = _ := by simp
  have hsize : (frame (cs 0) ++ (pre ++ rest)).length ≤ orderSize n p.keyLen (I.machine AE.Alg.enc).time := by
    simp [orderSize,sideBound,SigabaNeo.Tape.Prog.length_frame,klen]
    have := ctLen 0
    omega
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin]
  simp only [tailWord,RevocationTree.Batch.encode_append]
  rw [reorder_run _ _ _ pre rest klen hsize,PMF.pure_bind]
  congr 1
  rw [List.ofFn_succ (f := cs),SigabaNeo.Tape.Prog.encodeTuple_cons]
  simp [pre,rest,List.append_assoc]

open PRFOutputBlocks

noncomputable def prfLoss (s n L : ℕ) (r : PRF.Params) (p : Cipher.Params) (I : Impl AE.sig) (A : Machine) :=
  Real.sqrt ((budget p I (work p (PRG.paramsWord (params s r (n+1))) ((n+1)*r.outLen) L)
    n L (n+1) n A : ℝ)/2^s)

theorem real_bound (s : ℕ) (r : PRF.Params) (F : Impl PRF.sig) {n : ℕ}
    (e : Fin (n+1) ↪ (Fin r.inLen → Bool)) (hf : PRF.WellFormed r F) (hs : PRF.Secure r F)
    (gate : 2^s*Reduction.factor s r (n+1) e≤2^r.secBits)
    (p : Cipher.Params) (I : Impl AE.sig) (hw : r.outLen=p.keyLen)
    (hc : Cipher.SemanticallySecure p (cipher I)) (ms : Fin n → W) (m v : W)
    (hm : Cipher.IsMsg p m) (hv : Cipher.IsMsg p v) (hl : m.length=v.length)
    (L : ℕ) (hL : m.length≤L) (hms : ∀ i, (ms i).length≤L) (A : Machine) :
    let real := fun z => distribution p I (items (Fin.cons z ms)) (disclosed n) (keyTable r F e)
    let T := (I.machine AE.Alg.enc).time
    let B := (reorder (orderSize n p.keyLen T) (n*(2*p.keyLen+1))).andThenLin A
    |A.acceptProb (real m)-A.acceptProb (real v)| ≤ 2*prfLoss s n L r p I A +
      Real.sqrt ((CipherFixedQuery.factor (cipher I) m.length : ℝ)*
        (testBudget T (sideBound n p.keyLen T)*B.cost)/2^p.secBits) := by
  intro real T B
  have single (z : W) (hz : z.length≤L) :
      |A.acceptProb (real z)-B.acceptProb (exposed p I z ms)| ≤ prfLoss s n L r p I A := by
    have hi (a) (ha : a∈items (Fin.cons z ms)) : a.1≤n ∧ a.2.length≤L := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      refine ⟨by omega,?_⟩
      exact Fin.cases hz hms i
    have hj (j) (hj : j∈disclosed n) : j≤n := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
      exact i.isLt
    have h := bridge s r F e hf hs gate p I _ _ A n L hi hj
    rw [IndistBits] at h
    simp only [items,disclosed,List.length_ofFn] at h
    change |_ - ((reorder ..).andThenLin A).acceptProb _| ≤ _
    rw [ideal_decision]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀ (by positivity),mul_comm]
    simpa only [real,items,disclosed,hw] using h
  have a := single m hL
  have b := single v (hl ▸ hL)
  have c := exposed_bound p I hc ms m v hm hv hl B
  have d := abs_sub_le (A.acceptProb (real m)) (B.acceptProb (exposed p I m ms)) (A.acceptProb (real v))
  have f := abs_sub_le (B.acceptProb (exposed p I m ms)) (B.acceptProb (exposed p I v ms)) (A.acceptProb (real v))
  rw [abs_sub_comm (B.acceptProb (exposed p I v ms))] at f
  linarith

end Foundations.OTPublication

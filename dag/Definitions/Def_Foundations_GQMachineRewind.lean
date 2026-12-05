import Definitions.Def_Foundations_SigmaLabeledRewind
import Definitions.Def_Foundations_GQCheckedFork

/-! # RSA-root extraction by rewinding a GQ transcript machine
The source runs on the binary RSA challenge. Its marked control states specify
where replay stops logging coins. The only protocol obligations concern the
challenge atoms and the common commitment at that point. Acceptance checks the
actual bytes and the public RSA target. -/
namespace Foundations.GQMachineRewind
open SigabaNeo Cslib Turing MultiTapeMachine GQTape GQChecked GQCheckedFork
open ShamirRoot RSAHashWires RSAHashStages SigmaMachineRewind SigabaNeo.Lattices.Algo
def packetLen (w : ℕ) := bytes (sizes w)
noncomputable def joiner (w : ℕ) := route [packetLen w,packetLen w] (.cat (.reg 0) (.reg 1))
noncomputable def finish (w n e : ℕ) := (joiner w).M.andThenLin (recover w n e).M
open Classical in
noncomputable def ok (w n e y : ℕ) (a : W) := decide (stated w n e a ∧ value a 0=y)
open Classical in
noncomputable def root (w n e y : ℕ) (a : W) := decide (∃ u : U n, (u:ZMod n)^e=(y:ZMod n) ∧ a=word w u)
noncomputable def challenge (e : ℕ) (hp : e.Prime) (a : W) : Fin e := ⟨value a 2 % e,Nat.mod_lt _ hp.pos⟩

theorem packet_length (w n e : ℕ) [NeZero n] {a : W} (ha : stated w n e a) : a.length=packetLen w := by
  obtain ⟨k,t,c,z,_,_,_,_,rfl⟩ := limbs w a ha.1
  rw [packet,enc_len]
  simp [packetLen,sizes]

theorem extract (w n e y : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime)
    (a b : W) (ha : ok w n e y a=true) (hb : ok w n e y b=true)
    (commitment : value a 1=value b 1) (diff : challenge e hp a≠challenge e hp b) :
    ((finish w n e).run (encodeTuple [a,b])).map (root w n e y) true=1 := by
  classical
  obtain ⟨h1,k1⟩ := of_decide_eq_true ha
  obtain ⟨h2,k2⟩ := of_decide_eq_true hb
  obtain ⟨u,hu,run⟩ := GQCheckedFork.fork w n e hn hw he hp a b
    (by simp [run_validator _ _ _ hn hw he,h1]) (by simp [run_validator _ _ _ hn hw he,h2])
    (k1.trans k2.symm) commitment (fun h => diff (Fin.ext (congrArg (· % e) h)))
  have j := route_run [packetLen w,packetLen w] (.cat (.reg 0) (.reg 1)) [a,b]
    (by simp [packet_length w n e h1,packet_length w n e h2])
  simp only [eval,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at j
  have good : root w n e y (word w u)=true := by
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨u,k1 ▸ hu,rfl⟩
  rw [finish,Machine.run_andThenLin,joiner,j,PMF.pure_bind,run,PMF.pure_map,good,PMF.pure_apply_self]

theorem security {k m : ℕ} (N : MultiTapePTM k Bool (Fin m)) (stop : Fin m → Bool) (T w n e y : ℕ)
    [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime) (κ : ℝ)
    (atom : ∀ s∈(first N stop T (toBits w y)).support,∀ c,
      ((rest N (toBits w y) s).map (challenge e hp) c).toReal ≤ κ)
    (fixed : ∀ s∈(first N stop T (toBits w y)).support,∀ a∈(rest N (toBits w y) s).support,
      ∀ b∈(rest N (toBits w y) s).support,ok w n e y a=true → ok w n e y b=true → value a 1=value b 1) :
    let x := toBits w y
    let ε := (((Machine.ofPTM N T).run x).map (ok w n e y) true).toReal
    ε^2-κ*ε ≤ (((attack N stop T (finish w n e)).run x).map (root w n e y) true).toReal := by
  apply SigmaLabeledRewind.reduction _ N stop T _ _ _ _ κ atom
  intro s hs a ha b hb oa ob diff
  exact extract w n e y hn hw he hp a b oa ob (fixed s hs a ha b hb oa ob) diff

theorem uniform : ∃ K d : ℕ, ∀ k m (N : MultiTapePTM k Bool (Fin m)) stop T w n e,
    (attack N stop T (finish w n e)).cost ≤ K*((Machine.ofPTM N T).cost+w+e.size+1)^d := by
  let z := fun i : ℕ × ℕ × ℕ => i.1+i.2.2.size
  have hw : MerkleBounds.Poly z Prod.fst := MerkleBounds.linear (fun i => by unfold z;omega)
  have j : MerkleBounds.Poly z (fun i => (joiner i.1).bound) := by
    apply GQCost.rt
    all_goals simp only [packetLen,sizes,bytes,width,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul
  have ext : MerkleBounds.Poly z (fun i => (recover i.1 i.2.1 i.2.2).M.cost) := by
    obtain ⟨K,d,H⟩ := GQCheckedFork.uniform
    exact ⟨K,d,fun i => H ..⟩
  obtain ⟨C,d,h⟩ := ((MerkleBounds.const 500000).mul j).mul ext
  refine ⟨500000*101000000*C,d+1,?_⟩
  intro k m N stop T w n e
  have f : (finish w n e).cost ≤ C*(w+e.size+1)^d :=
    (Machine.cost_andThenLin_le_mul _ _).trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Stage.cost (joiner w)))).trans (h (w,n,e)))
  apply (cost N stop T _).trans
  let A := (Machine.ofPTM N T).cost
  change (500000*101000000)*A*_ ≤ _
  calc (500000*101000000)*A*_ ≤ (500000*101000000)*A*(C*(w+e.size+1)^d) := Nat.mul_le_mul_left _ f
       _ = (500000*101000000*C)*A*(w+e.size+1)^d := by ring
       _ ≤ (500000*101000000*C)*(A+w+e.size+1)*(A+w+e.size+1)^d := by gcongr <;> omega
       _ = _ := by rw [pow_succ];ring
end Foundations.GQMachineRewind

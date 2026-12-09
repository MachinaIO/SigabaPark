import Definitions.Def_Foundations_SigmaProverSecurity
import Definitions.Def_Foundations_GQMachineRewind

/-! # RSA inversion from a two-stage GQ impersonator
The inverter takes the encoded RSA challenge, saves one adversarial commitment
and private state and runs the response machine twice with independent fair
challenges. It verifies success using the canonical GQ acceptance predicate.
The challenge and common-commitment conditions follow from the actual circuit. -/
namespace Foundations.GQProverInverter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires GQTape GQChecked GQCheckedFork
open SigmaProverFork SigmaShares SigmaORView
def setupArg (w v : ℕ) := tuple [tuple [.reg 1,firstField 0 w],secondField 0 w v]
noncomputable def setup (w v : ℕ) (A : Machine) :=
  seq (routeN w [] (tuple [.input])) (seq (save [w] (.reg 0) (SigmaParallel.stage A))
    (route [limbs2 w v,w] (setupArg w v)))
def publicState (x : W) (i : W × W) := (encodeTuple [x,i.1],i.2)
noncomputable def inverter (w v h n e : ℕ) (A M : Machine) :=
  SigmaProverFork.inverter (w-h) (limbs2 w w) v h w (setup w v A).M M (GQMachineRewind.finish w n e)

theorem setup_run (w v : ℕ) (A : Machine) (x : W) (hx : x.length=w) (μ : PMF (W × W))
    (first : A.run x=μ.map report) (st : ∀ i∈μ.support,i.1.length=w ∧ i.2.length=v) :
    (setup w v A).M.run x=(μ.map (publicState x)).map report := by
  have wire := routing w [] (tuple [.input]) x hx
  have one : (routeN w [] (tuple [.input])).M.run x=PMF.pure (encodeTuple [x]) := by simpa [routeN,eval] using wire
  have m := save_law [w] (.reg 0) (SigmaParallel.stage A) [x] (by simp [hx])
  have entry : (SigmaParallel.stage A).M.run (eval id (encodeTuple [x]) [x] (.reg 0))=μ.map report := first
  rw [entry] at m
  rw [setup,followed _ _ _ _ one,ShamirRoot.seq,Machine.run_andThenLin,m,PMF.map_comp,PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro i hi
  let ws := [report i,x]
  have len : ws.map List.length=[limbs2 w v,w] := by simp [ws,len_report,(st i hi).1,(st i hi).2,hx]
  have f := firstField_eval ws 0 i.1 i.2 rfl
  have s := secondField_eval ws 0 i.1 i.2 rfl
  rw [(st i hi).1] at f;rw [(st i hi).1,(st i hi).2] at s
  have Eq : eval id (encodeTuple ws) ws (setupArg w v)=report (publicState x i) := by
    simp only [setupArg,eval_tuple,List.map_cons,List.map_nil,f,s,eval];rfl
  exact (route_run _ _ ws len).trans (congrArg PMF.pure Eq)

theorem field_values (p : ℕ) (x t c z : W) :
    let l := transcript p (encodeTuple [x,t]) c z
    value l 1=val t ∧ value l 2=val (extend p c) := by
  have e : transcript p (encodeTuple [x,t]) c z=encodeTuple [x,t,extend p c,z] := by
    simp [transcript,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have dec := decodeTuple_encodeTuple [x,t,extend p c,z]
  change decodeTuple 4 _=_ at dec
  simp [value,e,dec]

theorem diff {h : ℕ} (p : ℕ) (c d : C h) (ne : c≠d) : val (extend p (List.ofFn c))≠val (extend p (List.ofFn d)) := by
  intro eq
  have L : (extend p (List.ofFn c)).length=(extend p (List.ofFn d)).length := by simp [extend]
  have words : extend p (List.ofFn c)=extend p (List.ofFn d) := by
    rw [←toBits_val (extend p (List.ofFn c)),←toBits_val (extend p (List.ofFn d)),L,eq]
  exact ne (List.ofFn_injective (List.append_cancel_right words))

theorem extract_two (w n e y p h : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime)
    (t z s : W) (c d : C h) (ne : c≠d) :
    let l := transcript p (encodeTuple [toBits w y,t]) (List.ofFn c) z
    let r := transcript p (encodeTuple [toBits w y,t]) (List.ofFn d) s
    GQMachineRewind.ok w n e y l=true → GQMachineRewind.ok w n e y r=true →
      (((GQMachineRewind.finish w n e).run (encodeTuple [l,r])).map (GQMachineRewind.root w n e y)) true=1 := by
  classical
  intro l r hl hr
  have valid (x : W) (H : GQMachineRewind.ok w n e y x=true) : value x 2<e :=
    (of_decide_eq_true H).1.2.2.2.2.1
  have L := field_values p (toBits w y) t (List.ofFn c) z
  have R := field_values p (toBits w y) t (List.ofFn d) s
  apply GQMachineRewind.extract w n e y hn hw he hp l r hl hr (L.1.trans R.1.symm)
  intro eq
  have v := congrArg Fin.val eq
  change value l 2 % e=value r 2 % e at v
  rw [Nat.mod_eq_of_lt (valid l hl),Nat.mod_eq_of_lt (valid r hr)] at v
  exact diff p c d ne (L.2.symm.trans (v.trans R.2))

attribute [local irreducible] GQMachineRewind.finish GQMachineRewind.root GQMachineRewind.ok SigmaProverFork.inverter setup single Machine.run PMF.map
set_option maxHeartbeats 900000 in
theorem security (w v h n e y : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hp : e.Prime)
    (A M : Machine) (μ : PMF (W × W)) (first : A.run (toBits w y)=μ.map report)
    (st : ∀ i∈μ.support,i.1.length=w ∧ i.2.length=v)
    (resp : ∀ i∈μ.support,∀ c : W,c.length=h →
      ∀ z∈(M.run (encodeTuple [encodeTuple [toBits w y,i.1],i.2,c])).support,z.length=w) :
    let x := toBits w y
    let ε := (single (w-h) h (μ.map (publicState x)) M (GQMachineRewind.ok w n e y) true).toReal
    ε^2-ε/2^h ≤ (((inverter w v h n e A M).run x).map (GQMachineRewind.root w n e y) true).toReal := by
  let x := toBits w y
  dsimp only
  unfold inverter
  exact SigmaProverFork.security (w-h) (limbs2 w w) v h w (setup w v A).M M (GQMachineRewind.finish w n e) x (μ.map (publicState x)) (setup_run w v A x (by simp [x]) μ first st) (by
    intro i hi
    rw [PMF.mem_support_map_iff] at hi
    obtain ⟨q,hq,rfl⟩ := hi
    exact ⟨(len_report (x,q.1)).trans (by simp [x,(st q hq).1]),(st q hq).2⟩) (by
    intro i hi
    rw [PMF.mem_support_map_iff] at hi
    obtain ⟨q,hq,rfl⟩ := hi
    exact resp q hq) (GQMachineRewind.ok w n e y) (GQMachineRewind.root w n e y) (by
    intro i hi c d ne z _ t _
    rw [PMF.mem_support_map_iff] at hi
    obtain ⟨q,hq,rfl⟩ := hi
    dsimp only [publicState]
    exact extract_two w n e y (w-h) h hn hw he hp q.1 z t c d ne)
end Foundations.GQProverInverter

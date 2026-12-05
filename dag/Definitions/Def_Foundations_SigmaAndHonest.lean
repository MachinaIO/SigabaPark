import Definitions.Def_Foundations_SigmaSharesCost

/-! # AND commitment and prover state
Two independent first moves run on their branch inputs. The return packet
separates the public commitment pair from the private prover-state pair. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
namespace Foundations.SigmaAndHonest
open SigabaNeo SigabaNeo.Tape Cslib SigmaShares SigmaORView ShamirRoot RSAHashStages RSAHashWires
open GQTape GQCost MerkleBounds
def assembled (l r : Wd × Wd) := encodeTuple [encodeTuple [l.1,r.1],encodeTuple [l.2,r.2]]
noncomputable def commit (u v a b j k : ℕ) (M N : Machine) :=
  let r := limbs2 a j
  let s := limbs2 b k
  seq (SigmaParallel.stage (SigmaParallel.parallel u v r s M N).M) (route [r,s] (arrange a b j k false))

theorem support_width (D : PMF (Wd × Wd)) (a j : ℕ)
    (h : ∀ l∈D.support,l.1.length=a ∧ l.2.length=j) :
    ∀ w∈(D.map report).support,w.length=limbs2 a j := by
  intro w hw
  rw [PMF.mem_support_map_iff] at hw
  obtain ⟨p,hp,rfl⟩ := hw
  rw [len_report,(h p hp).1,(h p hp).2]

theorem commit_run (u v a b j k : ℕ) (M N : Machine) (x y : Wd) (hx : x.length=u) (hy : y.length=v)
    (μ ν : PMF (Wd × Wd)) (ml : M.run x=μ.map report) (mr : N.run y=ν.map report)
    (sl : ∀ l∈μ.support,l.1.length=a ∧ l.2.length=j) (sr : ∀ r∈ν.support,r.1.length=b ∧ r.2.length=k) :
    (commit u v a b j k M N).M.run (encodeTuple [x,y]) = SigmaCompose.pair μ ν assembled := by
  have br := SigmaParallel.run u v (limbs2 a j) (limbs2 b k) M N x y hx hy
    (ml ▸ support_width μ a j sl) (mr ▸ support_width ν b k sr)
  rw [ml,mr,SigmaCompose.pair_inputs] at br
  rw [commit,ShamirRoot.seq,Machine.run_andThenLin]
  simp only [SigmaParallel.stage,br]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro l hl
  rw [←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro r hr
  let ws := [report l,report r]
  have hs : ws.map List.length=[limbs2 a j,limbs2 b k] := by
    simp [ws,len_report,(sl l hl).1,(sl l hl).2,(sr r hr).1,(sr r hr).2]
  have A := firstField_eval ws 0 l.1 l.2 rfl
  have B := firstField_eval ws 1 r.1 r.2 rfl
  have C := secondField_eval ws 0 l.1 l.2 rfl
  have E := secondField_eval ws 1 r.1 r.2 rfl
  simp only [(sl l hl).1,(sl l hl).2,(sr r hr).1,(sr r hr).2] at A B C E
  have h := route_run _ (arrange a b j k false) ws hs
  change (route _ _).M.run (encodeTuple ws)=PMF.pure (assembled l r)
  simpa only [arrange,eval_tuple,Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,A,B,C,E,assembled] using h

theorem parallel_poly : SigmaSharesCost.P (fun i => (SigmaParallel.parallel i.u i.v (limbs2 i.a i.j) (limbs2 i.b i.k) i.M i.N).M.cost) := by
  obtain ⟨hu,hv,_,ha,hb,hj,hk,hm,hn⟩ := SigmaSharesCost.coord
  have r := SigmaSharesCost.lens ha hj
  have s := SigmaSharesCost.lens hb hk
  obtain ⟨K,d,h⟩ := SigmaParallel.uniform
  exact ((MerkleBounds.const K).mul (((((((hu.add hv).add r).add s).add hm).add hn).add (MerkleBounds.const 1)).pow d)).of_le
      (fun i => h ⟨i.u,i.v,limbs2 i.a i.j,limbs2 i.b i.k,i.M,i.N⟩)

theorem route_poly : SigmaSharesCost.P (fun i => (route [limbs2 i.a i.j,limbs2 i.b i.k] (arrange i.a i.b i.j i.k false)).bound) := by
    obtain ⟨hu,hv,_,ha,hb,hj,hk,hm,hn⟩ := SigmaSharesCost.coord
    have r := SigmaSharesCost.lens ha hj
    have s := SigmaSharesCost.lens hb hk
    apply rt
    all_goals simp only [bytes,width,tuple,arrange,firstField,secondField,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem uniform : ∃ K d : ℕ, ∀ i : SigmaSharesCost.Inputs,
    (commit i.u i.v i.a i.b i.j i.k i.M i.N).M.cost ≤ K*(SigmaSharesCost.size i+1)^d := by
  have both := sqStage (z:=SigmaSharesCost.size) (a:=fun i => SigmaParallel.stage (SigmaParallel.parallel i.u i.v (limbs2 i.a i.j) (limbs2 i.b i.k) i.M i.N).M)
    (b:=fun i => route [limbs2 i.a i.j,limbs2 i.b i.k] (arrange i.a i.b i.j i.k false)) parallel_poly route_poly
  exact both.of_le fun i => Stage.cost (commit i.u i.v i.a i.b i.j i.k i.M i.N)
end Foundations.SigmaAndHonest

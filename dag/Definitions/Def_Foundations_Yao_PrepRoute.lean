import Definitions.Def_Foundations_Yao_PrepBank

/-! Dynamic gate routing over the entire packed hybrid wire bank with the
prior-wire fallback and the next wire as the target. -/
namespace Foundations.Yao.PrepRoute
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM Turing.MultiTapeTM

def core (bits W inputs t : ℕ) : Prog 42 :=
  .prim (.copy 26 29) ⨾ mvL 8 26 ((inputs+1+t)*(2*bits+1)) ⨾
    GateRoute.gate bits W ⨾ DHM.unframeN 5 26 bits

structure Clean (s : Store 42) : Prop where
  five : s 5 = []
  six : s 6 = []
  seven : s 7 = []
  eight : s 8 = []
  nine : s 9 = []
  ten : s 10 = []
  twelve : s 12 = []

def after (s : Store 42) (gs : GateList) (past tail a d c : List Bool) :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    s (8 : Fin 42) past) 1 (encGates gs)) 3 a) 4 d) 5 c) 26 tail

theorem run_core (bits W n t : ℕ) (rs : List (List Bool)) (g : ℕ × ℕ) (gs : GateList)
    (s : Store 42) (hc : n+1+t < rs.length) (hr : ∀ r ∈ rs, r.length = bits)
    (hg : g.1 ≤ W ∧ g.2 ≤ W) (hs : s 1 = encGates (g::gs)) (hb : s 29 = encodeTuple rs)
    (h : Clean s) :
    let C := n+1+t
    let A := rd n t g.1
    let D := rd n t g.2
    run (core bits W n t) s = after s gs (encodeTuple (rs.take C)) (encodeTuple (rs.drop (C+1)))
      (rs.getD A []) (rs.getD D []) (rs.getD C []) := by
  intro C A D
  have hA : A < C := rd_lt ..
  have hD : D < C := rd_lt ..
  have hp : (rs.take C).length = C := by rw [List.length_take,Nat.min_eq_left hc.le]
  have ht := GarblePack.take_bank bits C rs hr
  have hd := WireRoute.drop_bank bits C rs hr
  let U := Function.update (Function.update s (8 : Fin 42) (encodeTuple (rs.take C))) 26 (encodeTuple (rs.drop C))
  let V := Function.update (Function.update (Function.update U (1 : Fin 42) (encGates gs)) 3 (rs.getD A [])) 4 (rs.getD D [])
  have hU : run (mvL 8 26 (C*(2*bits+1))) (Prim.apply (.copy 26 29) s) = U := by
    rw [run_mvL (by decide)]
    funext i;by_cases h8 : i=8 <;> by_cases h26 : i=26 <;> simp [h8,h26,U,Prim.apply,h.eight,hb,ht,hd]
  have lookup (i : ℕ) (hi : i < C) : (rs.take C).getD i [] = rs.getD i [] := by
    simp [List.getD,List.getElem?_take_of_lt hi]
  have hV : run (GateRoute.gate bits W) U = V := by
    rw [GateRoute.run_gate _ _ n t g gs (rs.take C) U hg.1 hg.2
      (fun r hh => hr _ (List.mem_of_mem_take hh)) hp (by simp [U]) (by simp [U,hs])
      (by simp [U,h.five]) (by simp [U,h.six]) (by simp [U,h.seven]) (by simp [U,h.nine])
      (by simp [U,h.ten]) (by simp [U,h.twelve]),lookup _ hA,lookup _ hD]
  have hnext : V 26 = Turing.MultiTapeTM.frame rs[C] ++ encodeTuple (rs.drop (C+1)) := by
    simp only [V,U,Function.update_of_ne (by decide : (26 : Fin 42) ≠ 4),
      Function.update_of_ne (by decide : (26 : Fin 42) ≠ 3),Function.update_of_ne (by decide : (26 : Fin 42) ≠ 1),
      Function.update_self]
    rw [← List.getElem_cons_drop hc];rfl
  have hcl := hr rs[C] (List.getElem_mem ..)
  rw [core,run_seq,run_prim,run_seq,hU,run_seq,hV,← hcl,DHM.run_unframeN (by decide) _ _ _ hnext]
  funext i
  by_cases h26 : i=26 <;> by_cases h5 : i=5 <;>
    simp [after,V,U,h26,h5,h.five,Function.update_apply]
  all_goals simp only [List.getElem?_eq_getElem (show C < rs.length from hc),Option.getD_some]

theorem cert (bits W n t : ℕ) : (core bits W n t).LoopFree ∧ (core bits W n t).CoinFree ∧
    pcount (core bits W n t) = 1+(2*((n+1+t)*(2*bits+1))+1)+pcount (GateRoute.gate bits W)+(3*bits+1) := by
  have a := cf_mvL (8 : Fin 42) 26 ((n+1+t)*(2*bits+1))
  have b := GateRoute.cf_gate bits W
  have c := DHM.cf_unframeN (5 : Fin 42) 26 bits
  exact ⟨⟨trivial,lf_mvL ..,GateRoute.lf_gate ..,DHM.lf_unframeN ..⟩,
    by simp_all [core,CoinFree,coinFreeB],by simp [core,pcount,pcount_mvL,DHM.pcount_unframeN];ring⟩

end Foundations.Yao.PrepRoute

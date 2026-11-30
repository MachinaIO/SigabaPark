import Definitions.Def_Foundations_IDClosedRewind
import Definitions.Def_Foundations_GQProverInverter

/-! # RSA inversion on the actual three-channel simulator's return format
Boneh–Shoup, Theorem 19.14. The simulator records only a challenge and
response on each pass. The wrapper carries the public key from its own
input around both passes. The RSA arithmetic only needs the common
commitment in its correctness proof. -/
namespace Foundations.GQDirectTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires GQTape SigmaShares SigmaORView
abbrev W := List Bool
def flatten := Expr.cat (.reg 0) (.framed (.reg 1))
def args (w h n : ℕ) := tuple [.literal (toBits w n),.reg 2,firstField 0 h,secondField 0 h w,
  firstField 1 h,secondField 1 h w]
noncomputable def finish (w h n e : ℕ) :=
  let l := limbs2 h w
  seq (route [limbs2 l l,w] flatten)
    (seq (route [l,l,w] (args w h n)) (GQExtract.extractor w h e))
noncomputable def wrap (w h n e : ℕ) (N : Machine) :=
  seq (routeN w [] (tuple [.input])) (seq (save [w] (.reg 0) (SigmaParallel.stage N)) (finish w h n e))
noncomputable def replay (p : ID.Params) (w h : ℕ) (A : Machine 3) :=
  Pipe.pipeM (IDClosedRewind.source p h A) (IDClosedRewind.mark p h A) (IDClosedRewind.clock p h w A)
noncomputable def inverter (p : ID.Params) (w h n e : ℕ) (A : Machine 3) :=
  (wrap w h n e (replay p w h A)).M
def pass (c z : W) := encodeTuple [c,z]
def passes (l r : W) := encodeTuple [l,r]

attribute [local irreducible] finish
theorem run (w h n e : ℕ) (N : Machine) (x : W) (len : x.length=w) :
    (wrap w h n e N).M.run x=(N.run x).bind (fun o => (finish w h n e).M.run (encodeTuple [o,x])) := by
  have a := routing w [] (tuple [.input]) x len
  have enc : (routeN w [] (tuple [.input])).M.run x=PMF.pure (encodeTuple [x]) := by simpa [routeN,eval] using a
  have s := save_law [w] (.reg 0) (SigmaParallel.stage N) [x] (by simp [len])
  rw [wrap,followed _ _ _ _ enc,ShamirRoot.seq,Machine.run_andThenLin,s,PMF.bind_map]
  rfl

theorem recover (w h n e : ℕ) [NeZero n] (y t z z' : U n) (c d : Fin e)
    (hn : 1<n) (hw : n<2^w) (hh : 0<h) (hp : e.Prime) (hc : c.val<2^h) (hd : d.val<2^h)
    (ne : c≠d) (acc : z^e=t*y^c.val) (acc' : z'^e=t*y^d.val) :
    let l := pass (toBits h c.val) (word w z)
    let r := pass (toBits h d.val) (word w z')
    ∃ u : U n,u^e=y ∧ (finish w h n e).M.run (encodeTuple [passes l r,word w y])=PMF.pure (word w u) := by
  intro l r
  obtain ⟨u,root,act⟩ := GQExtract.extract_run w h e y t z z' c d hn hw hh hp hc hd ne acc acc'
  refine ⟨u,root,?_⟩
  let k := limbs2 h w
  have len (a : Fin e) (b : U n) : (pass (toBits h a.val) (word w b)).length=k := by
    simpa only [length_toBits,word,report,pass,k] using len_report (toBits h a.val,word w b)
  have ll : l.length=k := len c z
  have lr : r.length=k := len d z'
  have both : (passes l r).length=limbs2 k k := (len_report (l,r)).trans (by rw [ll,lr])
  have f := route_run [limbs2 k k,w] flatten [passes l r,word w y] (by simp [both,word])
  have fe : eval id (encodeTuple [passes l r,word w y]) [passes l r,word w y] flatten=encodeTuple [l,r,word w y] := by
    simp [flatten,eval,passes,encodeTuple_cons,encodeTuple_nil,List.append_assoc,frame_id]
  rw [fe] at f
  let ws := [l,r,word w y]
  have a := firstField_eval ws 0 (toBits h c.val) (word w z) rfl
  have b := secondField_eval ws 0 (toBits h c.val) (word w z) rfl
  have q := firstField_eval ws 1 (toBits h d.val) (word w z') rfl
  have v := secondField_eval ws 1 (toBits h d.val) (word w z') rfl
  simp only [word,length_toBits] at a b q v
  have routed := route_run [k,k,w] (args w h n) ws (by simp [ws,ll,lr,word])
  have ae : eval id (encodeTuple ws) ws (args w h n)=encodeTuple
      [toBits w n,word w y,toBits h c.val,word w z,toBits h d.val,word w z'] := by
    simp only [args,eval_tuple,List.map_cons,List.map_nil,a,b,q,v,eval,List.map_id];rfl
  rw [ae] at routed
  rw [finish,followed _ _ _ _ f,followed _ _ _ _ routed];exact act
end Foundations.GQDirectTape

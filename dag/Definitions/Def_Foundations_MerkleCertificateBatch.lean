import Definitions.Def_Foundations_MerkleInternalKeys

/-! # Raw indexed certificates for every edge of a Merkle signing path
The root and derived child keys consist of a public-key prefix and a secret
suffix. The indexed signer receives the parent secret, branch label, and
either the child public key or the leaf message. A clocked batch retains all
child public keys ahead of the resulting signatures. -/
namespace Foundations.MerkleCertificateBatch
open SigabaNeo Cslib RSAHashWires RSAHashStages
abbrev W := List Bool

def key (d j : ℕ) : Expr := if j=0 then .reg 1 else .reg (1+d+j)
def pk (L : ℕ) (e : Expr) := Expr.take L e
def arg (L d j : ℕ) := tuple [.drop L (key d j),.reg (2+j),
  if j+1<d then pk L (key d (j+1)) else .reg 0]
def prep (L d : ℕ) := tuple (((List.range d).map (arg L d))++
  ((List.range (d-1)).map fun j => pk L (key d (j+1))))
def ks (w d m k : ℕ) := MerkleInternalKeys.layout w d m k++List.replicate (d-1) k

def calls (L : ℕ) (m root : W) (p children : List W) := (List.range p.length).map fun j =>
  encodeTuple [((root::children).getD j []).drop L,p.getD j [],
    if j+1<p.length then (children.getD j []).take L else m]

theorem key_eval (x m root : W) (p ch : List W) (j : ℕ) :
    eval id x ((m::root::p)++ch) (key p.length j)=(root::ch).getD j [] := by
  cases j with
  | zero => simp [key,eval,List.getD]
  | succ j =>
    have e : 1+p.length+(j+1)=(p.length+j)+1+1 := by omega
    simp [key,eval,List.getD,e,List.getElem?_append,show ¬p.length+j<p.length by omega]

theorem layout_law (w m k L : ℕ) (msg root : W) (p ch : List W) (hm : msg.length=m) (hk : root.length=k)
    (wp : ∀ i∈p,i.length=w) (count : ch.length=p.length-1) (wk : ∀ i∈ch,i.length=k) :
    (route (ks w p.length m k) (prep L p.length)).M.run (encodeTuple ((msg::root::p)++ch))=
      PMF.pure (encodeTuple (calls L msg root p ch++ch.map (List.take L))) := by
  rw [route_run _ _ _ (by simp [ks,MerkleInternalKeys.layout,List.map_append,hm,hk,
    HORSTManyPaths.field_lengths p _ wp,HORSTManyPaths.field_lengths ch _ wk,count])]
  let x:=encodeTuple ((msg::root::p)++ch)
  change PMF.pure (eval id x ((msg::root::p)++ch) _)=_
  simp only [prep,eval_tuple,List.map_append,List.map_map,Function.comp_def]
  have E (j : ℕ) : eval id x (msg::root::(p++ch)) (key p.length j)=(root::ch).getD j [] := key_eval ..
  congr 2
  apply congrArg₂ List.append
  · apply List.map_congr_left;intro j hj;have lt:=List.mem_range.mp hj
    by_cases h : j+1<p.length <;>
      simp [arg,calls,pk,h,eval_tuple,E,eval,List.getD,
        show 2+j=j+1+1 by omega,List.getElem?_append,lt]
  · apply List.ext_getElem (by simp [count])
    intro j hj hj';simp [pk,eval,E,List.getD,show j<ch.length by simpa using hj']

def cap (w d m k : ℕ) := 2*(k+w+k+m)+3+d
noncomputable def machine (w d m k L : ℕ) (S Q : Machine) :=
  (route (ks w d m k) (prep L d)).M.andThenLin
    (RevocationTree.Batch.machine S Q (S.time+cap w d m k) d (d-1))

theorem execution (w m k L : ℕ) (msg root : W) (p ch : List W) (hm : msg.length=m) (hk : root.length=k)
    (wp : ∀ i∈p,i.length=w) (count : ch.length=p.length-1) (wk : ∀ i∈ch,i.length=k) (S Q : Machine) :
    (machine w p.length m k L S Q).run (encodeTuple ((msg::root::p)++ch))=
      (RevocationTree.Batch.allCalls S (calls L msg root p ch)).bind fun sigs =>
        Q.run (encodeTuple (ch.map (List.take L)++sigs)) := by
  rw [machine,Machine.run_andThenLin,layout_law _ _ _ _ _ _ _ _ hm hk wp count wk,PMF.pure_bind]
  have num : (calls L msg root p ch).length=p.length := by simp [calls]
  have h:=RevocationTree.Batch.run_machine S Q (S.time+cap w p.length m k) (calls L msg root p ch)
    (ch.map (List.take L)) (Nat.le_add_right ..)
  simp only [num,List.length_map,count] at h;apply h
  have len {l : List W} {n : ℕ} (hl : ∀ z∈l,z.length=n) (j : ℕ) : (l.getD j []).length≤n := by
    by_cases hj : j<l.length <;> simp [List.getD,hj,hl _ (List.getElem_mem ..)]
  intro v hv;rcases List.mem_append.mp hv with hv|hv
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
    have rootLen : ∀ z∈root::ch,z.length=k := by simpa using And.intro hk wk
    have a:=len rootLen j;have b:=len wp j;have c:=len wk j
    simp only [SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_nil,
      List.length_append,SigabaNeo.Tape.Prog.length_frame,List.length_drop]
    have bnd : (if j+1<p.length then (ch.getD j []).take L else msg).length≤k+m := by
      split <;> (try simp only [List.length_take]) <;> omega
    unfold cap;omega
  · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hv;simp [cap,wk c hc];omega

noncomputable def pathMachine (w d m k L : ℕ) (D S Q : Machine) :=
  MerkleInternalKeys.machine w d m k D (machine w d m k L S Q)

theorem path (w m k L : ℕ) (msg root : W) (p : List W) (hm : msg.length=m) (hk : root.length=k)
    (wp : ∀ i∈p,i.length=w) (D S Q : Machine) (F : List W → W)
    (derive : ∀ j,j<p.length-1 → D.run (encodeTuple (p.take (j+1)))=PMF.pure (F (p.take (j+1))))
    (kw : ∀ j,j<p.length-1 → (F (p.take (j+1))).length=k) :
    let ch:=(List.range (p.length-1)).map fun j => F (p.take (j+1))
    (pathMachine w p.length m k L D S Q).run (encodeTuple (msg::root::p))=
      (RevocationTree.Batch.allCalls S (calls L msg root p ch)).bind fun sigs =>
        Q.run (encodeTuple (ch.map (List.take L)++sigs)) := by
  dsimp only
  rw [pathMachine,MerkleInternalKeys.fixed _ _ _ _ _ _ hm hk wp _ _ F derive,execution _ _ _ _ _ _ _ _ hm hk wp (by simp)]
  intro v hv;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv;exact kw j (List.mem_range.mp hj)
end Foundations.MerkleCertificateBatch

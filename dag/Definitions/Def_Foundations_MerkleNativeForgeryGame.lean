import Definitions.Def_Foundations_MerkleNativeExtraction
import Definitions.Def_Foundations_MerkleSlotExperiment

/-! # Fixed-depth native extraction in the adaptive Merkle planting game
Run one fixed terminal machine on each transcript. A good forgery supplies
one planted slot whose resulting output authenticates a fresh indexed
message, even when the other transcripts are malformed or exceed capacity. -/
namespace Foundations.MerkleNativeForgeryGame
open SigabaNeo Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreePlantedNode
open MerkleNativeExtraction MerkleSlotExtraction MerkleSlotExperiment
open MerkleIssuedTape (W rows table)
abbrev V := View W W W W
abbrev Verify := W → W → W → W → Prop

def ordinal {I X : Type} [DecidableEq I] (l : List (List I × X)) (u : Node I) := (order l).idxOf u
def pk (v : V) (u : Node W) := (node v u).1
def path (v : V) := plan v.message [] v.path v.certs v.last
def rs (v : V) := rows (pk v) v.log
def input (v : V) := encodeTuple (MerkleFreshBatch.calls (rs v) (path v).1++[encodeTuple (MerkleFreshBatch.payloads (path v).1),(path v).2])
structure Budget where
  entry : ℕ
  count : ℕ
  query : ℕ
  field : ℕ
  batch : ℕ
def Fits (b : Budget) (v : V) :=
  let a:=path v;let t:=rs v
  t.length≤b.count ∧ (∀ e∈table t,GGMHM.EntOK b.entry e) ∧
  (∀ z∈a.1,(MerkleFreshBatch.req (table t) z).length≤b.query) ∧
  (∀ z∈a.1,z.2.length≤b.field ∧ (MerkleFreshBatch.answer t z).length≤b.field) ∧
  (encodeTuple (MerkleFreshBatch.payloads a.1)).length≤b.field ∧ a.2.length≤b.field ∧
  (encodeTuple (a.1.map (MerkleFreshBatch.answer t))).length≤b.field ∧
  (Cascade.RedLookup.lookupM b.entry b.count b.query).time≤b.batch ∧
  ∀ z∈MerkleFreshBatch.calls t a.1++[encodeTuple (MerkleFreshBatch.payloads a.1),a.2],z.length≤b.batch
noncomputable def terminal (b : Budget) (d : ℕ) := MerkleFreshBatch.machine b.entry b.count b.query b.field b.batch (d-1)

def accepts (verify : Verify) (v : V) (g : ℕ) (raw : W) :=
  ∃ u i w c,raw=code (u,i,w,c) ∧ ordinal v.log u=g ∧ verify (v.pub g) i w c ∧
    ¬MerkleSlotConsistency.forwarded v.pub id g v.log i w ∧
    ∀ j a b,MerkleSlotConsistency.forwarded v.pub id g v.log j a → MerkleSlotConsistency.forwarded v.pub id g v.log j b → a=b

theorem depth (verify : Verify) (m : W) :
    ∀ (v : Node W) k (p : List W) cs last,check id verify m k p cs last →
      (plan m v p cs last).1.length=p.length-1
  | _,_,[],_,_,h => False.elim h
  | _,_,[_],[],none,h => False.elim h
  | _,_,[_],[],some _,_ => rfl
  | _,_,[_],_::_,last,h => by cases last <;> contradiction
  | _,_,_::_::_,[],_,h => False.elim h
  | v,k,i::j::p,(k',c)::cs,last,h => by
    have hh:=depth verify m (v++[i]) k' (j::p) cs last h.2
    simp [plan] at hh ⊢;omega

noncomputable def trial (b : Budget) (d : ℕ) (verify : Verify) (v : V) (g : ℕ) :=
  ((terminal b d).run (input v)).map (test (accepts verify v g))

theorem hit (b : Budget) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (verify : Verify) (v : V)
    (h : good id verify d Q v) (fit : Fits b v) :
    ∃ g : Fin (Q*d),trial b d verify v g=PMF.pure true := by
  obtain ⟨g,i,w,c,ext,ok,fresh,unique⟩:=MerkleSlotExtraction.hit id Function.injective_id verify d Q hd v h
  have plen := depth verify v.message [] (node v []).1 v.path v.certs v.last h.2.2.2.2.1
  rw [h.2.2.1] at plen
  obtain ⟨cnt,ent,query,field,ha,hf,hr,t,all⟩:=fit
  have law := MerkleNativeExtraction.execution b.entry b.count b.query b.field b.batch (pk v) v.log v.message
    v.path v.certs v.last cnt ent query field ha hf hr t all
  have rn : (terminal b d).run (input v)=PMF.pure (enc (findEdge (node v) id v.log v.message [] v.path v.certs v.last)) := by
    change _=PMF.pure (enc (findEdge (fun u => (pk v u,())) id v.log v.message [] v.path v.certs v.last))
    simpa only [terminal,input,rs,path,plen] using law
  unfold MerkleSlotExtraction.extract at ext
  cases he : findEdge (node v) id v.log v.message [] v.path v.certs v.last with
  | none => simp [he] at ext
  | some e =>
    obtain ⟨u,j,x,s⟩:=e
    simp [he] at ext
    obtain ⟨same,rfl,rfl,rfl⟩:=ext
    refine ⟨g,?_⟩
    rw [trial,rn,PMF.pure_map,he]
    have yes : accepts verify v g.val (code (u,j,x,s)):=⟨u,j,x,s,rfl,same,ok,fresh,unique⟩
    simp [enc,test,yes]

theorem adaptive {S Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × S) (fallback : W × S)
    (b : Budget) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (sign : S → W → W → W)
    (verify : Verify) (A : Attacker W W W W)
    (fit : ∀ v∈(honestViews gen fallback (Q*d) id sign A).support,good id verify d Q v → Fits b v) :
    ((honestViews gen fallback (Q*d) id sign A).map (test (good id verify d Q))) true ≤
      (Q*d : ℕ)*(((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (planted gen fallback g id sign A).bind fun v => trial b d verify v g.val) true) := by
  classical
  let mu:=honestViews gen fallback (Q*d) id sign A
  let guesses:=uniformOfFintype (Fin (Q*d))
  simp only [views]
  rw [PMF.bind_comm guesses mu,←PMF.bind_pure_comp,PMF.bind_apply,PMF.bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_le_tsum;intro v
  by_cases mem : v∈mu.support
  · by_cases good' : good id verify d Q v
    · obtain ⟨g,wins⟩:=hit b d Q hd verify v good' (fit v mem good')
      have part : guesses g≤(guesses.bind (fun j => trial b d verify v j.val)) true := by
        rw [PMF.bind_apply];apply le_trans _ (ENNReal.le_tsum g);simp [wins]
      have pos : (↑(Q*d) : ENNReal)≠0:=by exact_mod_cast NeZero.ne (Q*d)
      have inv:=ENNReal.mul_inv_cancel pos (ENNReal.natCast_ne_top _)
      have point:=mul_le_mul_of_nonneg_left part (zero_le (a:=(↑(Q*d):ENNReal)))
      have weight : guesses g=(↑(Q*d):ENNReal)⁻¹:=by simp only [guesses,uniformOfFintype_apply,Fintype.card_fin]
      rw [weight,inv] at point
      simpa [Function.comp_def,test,good',mul_left_comm,mu] using mul_le_mul_of_nonneg_left point (zero_le (a:=mu v))
    · simp [Function.comp_def,test,good']
  · have none:=(PMF.apply_eq_zero_iff ..).mpr mem
    change (honestViews gen fallback (Q*d) id sign A) v=0 at none
    simp [none]
end Foundations.MerkleNativeForgeryGame

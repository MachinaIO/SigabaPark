import Definitions.Def_Foundations_NMAC_Cap
import Definitions.Def_Foundations_NMAC_QueryCheck
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # The serialized fresh-answer table used in the NMAC game -/
namespace Foundations.NMAC.FreshTable
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.Cascade.RedLookup Foundations.GGM

def tags (st : VTab) : VTable := st.map fun e => (encodeTuple e.1,false,e.2)
def cache (st : VTab) := tableWord (tags st)
def enc (N : ℕ) (st : VTab) := encodeTuple [cache st,PairMachine.table st,unary (N-st.length)]

def entryBound (p : PrefixFreePRF.Params) :=
  2*Separate.wordBound p.blockLen p.maxBlocks + 2*p.outLen + 6

def bound (p : PrefixFreePRF.Params) (N : ℕ) :=
  2*(N*(2*entryBound p+1))+2*PairMachine.tableBound p.blockLen p.maxBlocks N + 2*N + 3

theorem tagOk (p : PrefixFreePRF.Params) (N : ℕ) (st : VTab) (hs : Cap.Good p N st) :
    ∀ e ∈ tags st, EntOK (entryBound p) e := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx,hy⟩ := hs.2 a ha
  unfold EntOK entryBound
  rw [encE,PRFMAC.length_three,Separate.length_query p.blockLen a.1 hx.2,hy]
  have le := Nat.mul_le_mul_right (2*p.blockLen+1) hx.1
  simp [Separate.wordBound]
  omega

theorem enc_length (p : PrefixFreePRF.Params) (N : ℕ) (st : VTab) (hs : Cap.Good p N st) :
    (enc N st).length ≤ bound p N := by
  have hc : (cache st).length ≤ N*(2*entryBound p+1) :=
    (length_tableWord _ _ (tagOk p N st hs)).trans (Nat.mul_le_mul_right _ (by simpa [tags] using hs.1))
  have ht (ss : VTab) (hh : ∀ e ∈ ss, PrefixFreePRF.IsInput p e.1) :
      (PairMachine.table ss).length ≤ PairMachine.tableBound p.blockLen p.maxBlocks ss.length := by
    induction ss with
    | nil => simp [PairMachine.table,PairMachine.keys,PairMachine.tableBound,encodeTuple_nil]
    | cons x xs ih =>
      have hx := hh x (by simp)
      have le := Nat.mul_le_mul_right (2*p.blockLen+1) hx.1
      have ht := ih (fun e he => hh e (by simp [he]))
      change (MultiTapeTM.frame (encodeTuple x.1) ++ PairMachine.table xs).length ≤ _
      rw [List.length_append,length_frame,Separate.length_query p.blockLen x.1 hx.2]
      unfold PairMachine.tableBound Separate.wordBound at *
      simp only [List.length_cons,Nat.add_mul,one_mul]; omega
  have hk : (PairMachine.table st).length ≤ PairMachine.tableBound p.blockLen p.maxBlocks N := (ht st (fun e he => (hs.2 e he).1)).trans (Nat.mul_le_mul_right _ hs.1)
  unfold enc bound
  rw [PRFMAC.length_three]
  simp only [unary,List.length_replicate]
  omega

theorem cache_snoc (st : VTab) (xs : List (List Bool)) (v : List Bool) :
    cache (st ++ [(xs,v)]) = cache st ++ MultiTapeTM.frame (encE (encodeTuple xs,false,v)) := by
  simp [cache,tags,tableWord,encodeTuple_append',encodeTuple_single]

theorem table_snoc (st : VTab) (xs : List (List Bool)) (v : List Bool) :
    PairMachine.table (st ++ [(xs,v)]) = PairMachine.table st ++ MultiTapeTM.frame (encodeTuple xs) := by
  simp [PairMachine.table,PairMachine.keys,encodeTuple_append',encodeTuple_single]

theorem look (st : VTab) (xs : List (List Bool)) :
    lookV (tags st) (encodeTuple xs) =
      (st.find? fun e => decide (e.1 = xs)).map (fun e => (false,e.2)) := by
  simp [lookV,tags,List.find?_map,Function.comp_def,encodeTuple_injective.eq_iff,Option.map_map]

def decode (p : PrefixFreePRF.Params) (q : List Bool) (st : VTab) (N : ℕ) (v : List Bool) : List Bool :=
  if st.length < N ∧ QueryCheck.accept p q then
    match lookV (tags st) q with
    | some (_,a) => encodeTuple [a,enc N st]
    | none => encodeTuple [v,encodeTuple [cache st ++ MultiTapeTM.frame (encE (q,false,v)),
        PairMachine.table st ++ MultiTapeTM.frame q,unary (N-st.length-1)]]
  else encodeTuple [[],enc N st]

theorem decode_law (p : PrefixFreePRF.Params) (N : ℕ) (q : Fin 1 × List Bool) (st : VTab) :
    (uniformWord p.outLen).map (fun v => decode p q.2 st N v) =
      (Cap.oracle p N q st).map fun r => encodeTuple [r.1,enc N r.2] := by
  classical
  by_cases hc : st.length < N
  · rw [Cap.oracle,if_pos hc,Cap.fresh,VarPRF.vlOracle]
    cases he : decodeBy PrefixFreePRF.tupleEmb q.2 with
    | none =>
      have hn : QueryCheck.accept p q.2 = false := by
        apply Bool.eq_false_iff.mpr; intro h
        obtain ⟨_,hd,_⟩ := (QueryCheck.accept_eq ..).mp h; simp [he] at hd
      simp [decode,hn,← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]
    | some xs =>
      have hq : encodeTuple xs = q.2 := by
        unfold decodeBy at he
        split at he
        · rename_i hr
          obtain rfl := Option.some.inj he
          exact Classical.choose_spec hr
        · contradiction
      by_cases hx : PrefixFreePRF.IsInput p xs
      · have ha := (QueryCheck.accept_eq ..).mpr ⟨xs,he,hx⟩
        simp only [if_pos hx,decode,hc,ha,and_self,ite_true]
        rw [← hq,look]
        cases hf : st.find? (fun e => decide (e.1 = xs)) with
        | some e => simp [← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]
        | none => simp [enc,cache_snoc,table_snoc,PMF.map_comp,Function.comp_def,Nat.sub_sub]
      · have ha : QueryCheck.accept p q.2 = false := by
          apply Bool.eq_false_iff.mpr; intro h
          obtain ⟨t,ht,hv⟩ := (QueryCheck.accept_eq ..).mp h
          rw [he] at ht; exact hx (Option.some.inj ht ▸ hv)
        simp [decode,ha,hx,← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]
  · simp [Cap.oracle,decode,hc,← PMF.bind_pure_comp,Function.comp_def,PMF.bind_const]

end Foundations.NMAC.FreshTable

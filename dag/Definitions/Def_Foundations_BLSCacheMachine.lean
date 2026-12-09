import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Shared private BLS table on tapes

The tag is the programming mark and the payload is the encoded mask.
Both kinds of public query use the same key. A hit retains the original
mark and mask, even when the supplied fallback is different. A miss prepends
one entry to the old tape. The fallback entry is supplied in framed fields
so it can be produced by the sampling stage. -/
namespace Foundations.BLSCacheMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGM GGMHM GlueP
open Cascade.RedLookup ElGamalM
abbrev W := List Bool
abbrev Entry := Bool × W
def input (q : W) (st : VTable) (e : Entry) :=
  encodeTuple [q,tableWord st,encE (q,e),[e.1],e.2]
def output (st : VTable) (e : Entry) := encodeTuple [[e.1],e.2,tableWord st]
def step (q : W) (st : VTable) (e : Entry) : Entry × VTable :=
  match lookV st q with
  | some hit => (hit,st)
  | none => (e,(q,e)::st)

def body (E N B : ℕ) : Prog 42 :=
  .prim (.copy 12 11) ⨾ scanL E N ⨾
  .ifBlank 18 (frmN 31 27 B ⨾ mvL 31 11 B ⨾ frmL 41 B [28,29,31])
    (frmL 41 B [19,20,11])

def ins : List (Fin 42) := [10,11,27,28,29]
noncomputable def machine (E N B : ℕ) := parseM ins (body E N B) (B+1) B

theorem lf (E N B : ℕ) : (body E N B).LoopFree :=
  ⟨trivial,lf_scanL ..,⟨lf_frmN ..,lf_mvL ..,lf_frmL ..⟩,lf_frmL ..⟩

theorem cf (E N B : ℕ) : (body E N B).CoinFree := by
  unfold body
  repeat' first | exact cf_scanL .. | exact cf_frmN .. | exact cf_mvL .. | exact cf_frmL .. | rfl | apply EtMR.cf_seq2 | apply And.intro

def room (E N : ℕ) := 20*(E+1)*(N+2)

theorem law (E N : ℕ) (q : W) (st : VTable) (e : Entry) (hn : st.length ≤ N)
    (ok : ∀ a ∈ st, EntOK E a) (fresh : EntOK E (q,e)) :
    (machine E N (room E N)).run (input q st e) =
      PMF.pure (output (step q st e).2 (step q st e).1) := by
  let B := room E N
  have table := (length_tableWord E st ok).trans (Nat.mul_le_mul_right _ hn)
  have en : (encE (q,e)).length < E := fresh
  have l := en
  simp [encE,PRFMAC.length_three] at l
  have hb : (N+1)*(2*E+1)+E+5 ≤ B := by dsimp [B,room]; nlinarith
  rw [Nat.add_mul,one_mul] at hb
  have input_bound : (input q st e).length ≤ B := by
    simp [input,encodeTuple_cons,encodeTuple_nil,length_frame]
    dsimp [B,room]; nlinarith
  have sz : ∀ w ∈ [q,tableWord st,encE (q,e),[e.1],e.2],w.length<B+1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl|rfl|rfl|rfl|rfl) <;> simp <;> omega
  rw [input,machine,run_parseM ins (by unfold Reserved ins; decide) _ (lf ..) (cf ..) _ _ _
    rfl sz input_bound]
  let S := ld ins [q,tableWord st,encE (q,e),[e.1],e.2]
  let U := Prim.apply (.copy (12 : Fin 42) 11) S
  change PMF.pure (run (body E N B) S 41) = _
  rw [body,run_seq,run_prim,run_seq,run_scanL E N st U hn rfl rfl rfl rfl rfl rfl rfl ok]
  let z := scanEff U st
  have preserve (j : Fin 42) (h : j.val<12 ∨ 23<j.val) : z j = U j :=
    scanEff_other _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h11 : z 11 = tableWord st := preserve 11 (by decide)
  have h27 : z 27 = encE (q,e) := preserve 27 (by decide)
  have h28 : z 28 = [e.1] := preserve 28 (by decide)
  have h29 : z 29 = e.2 := preserve 29 (by decide)
  have h31 : z 31 = [] := preserve 31 (by decide)
  have h41 : z 41 = [] := preserve 41 (by decide)
  have regs := scanEff_lookup st U (by rfl)
  change (z 18,z 19,z 20) = (match lookV st q with | some v => ([true],[v.1],v.2) | none => ([],[],[])) at regs
  change PMF.pure (run _ z 41) = _
  cases hit : lookV st q with
  | some v =>
    rw [hit] at regs
    simp only [Prod.mk.injEq] at regs
    obtain ⟨h18,h19,h20⟩ := regs
    have hv := lookV_len E st q ok
    rw [hit] at hv
    change v.2.length<E+1 at hv
    rw [run_ifBlank,if_neg (by rw [h18];decide),run_frmL _ _ _ _ (by decide) (by decide)
      (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro j (rfl|rfl|rfl) <;>
          simp [h19,h20,h11] <;> omega)]
    simp [step,hit,output,h19,h20,h11,h41]
  | none =>
    rw [hit] at regs
    simp only [Prod.mk.injEq] at regs
    rw [run_ifBlank,if_pos regs.1,run_seq,run_frmN (by decide) B _ (by rw [h27];omega),
      run_seq,run_mvL (by decide) B]
    have hl : (tableWord st).length ≤ B := by omega
    have hj : (MultiTapeTM.frame (encE (q,e)) ++ tableWord st).length ≤ B := by
      rw [List.length_append,length_frame]; nlinarith
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro j (rfl|rfl|rfl) <;>
        simp [Function.update_apply,h28,h29,h31,h27,h11,List.take_of_length_le hl,length_frame] <;> omega)]
    change (encodeTuple (st.map encE)).length ≤ B at hl
    simp [step,hit,output,tableWord,Function.update_apply,h28,h29,h31,h27,h11,h41,
      List.take_of_length_le hl,encodeTuple_cons]

theorem cost (E N : ℕ) :
    (machine E N (room E N)).cost ≤ KM*(room E N+5*(8*(room E N+1)+2)+
      (N*(32*E+25)+50*(room E N)+100)+2)^2 := by
  apply (cost_parseM_le ins (lf E N _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [ins,body,pcount,pcount_scanL,pcount_frmN,pcount_frmL,pcount_mvL]; omega

end Foundations.BLSCacheMachine

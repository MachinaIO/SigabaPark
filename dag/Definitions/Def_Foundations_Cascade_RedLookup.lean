import Definitions.Def_Foundations_Impl_GGM_HMTable
import Definitions.Def_Foundations_Cascade_Node
import Definitions.Def_Foundations_GlueP

/-! # Tape lookup for the cascade and NMAC reductions

An entry carries its encoded node, a tag, and a value. A hit returns all
three result registers (presence, tag, value), which distinguishes a stored
empty word from a miss. The finite control depends on size bounds alone. -/
namespace Foundations.Cascade.RedLookup
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GGM Foundations.GGMHM Foundations.GlueP

def tableWord (st : VTable) := encodeTuple (st.map encE)

def resultWord : Option (Bool × List Bool) → List Bool
  | none => encodeTuple [[],[],[]]
  | some (tag,v) => encodeTuple [[true],[tag],v]

def bodyP (Be cap : ℕ) : Prog 42 :=
  scanL Be cap ⨾ frmL 41 (Be+1) [18,19,20]

theorem lf_bodyP (Be cap : ℕ) : (bodyP Be cap).LoopFree :=
  ⟨lf_scanL ..,lf_frmL ..⟩

theorem cf_bodyP (Be cap : ℕ) : (bodyP Be cap).CoinFree :=
  EtMR.cf_seq2 (cf_scanL ..) (cf_frmL ..)

noncomputable def lookupM (Be cap B : ℕ) : Machine :=
  parseM [10,12] (bodyP Be cap) (B+1) B

theorem run_lookupM (Be cap B : ℕ) (st : VTable) (q : List Bool) (hc : st.length ≤ cap)
    (he : ∀ e ∈ st, EntOK Be e) (hB : (encodeTuple [q,tableWord st]).length ≤ B) :
    (lookupM Be cap B).run (encodeTuple [q,tableWord st]) = PMF.pure (resultWord (lookV st q)) := by
  have hb := hB
  rw [PRFMAC.length_two] at hb
  rw [lookupM,run_parseM _ (by unfold Reserved; decide) _ (lf_bodyP ..) (cf_bodyP ..) _ _ _
    rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl) <;> omega) hB]
  set S := ld ([10,12] : List (Fin 42)) [q,tableWord st] with hS
  rw [bodyP,run_seq,run_scanL Be cap st S hc rfl rfl rfl rfl rfl rfl rfl he]
  have hs := scanEff_lookup st S (by rfl)
  have h41 : scanEff S st 41 = [] :=
    (scanEff_other st S 41 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans rfl
  change (scanEff S st 18,scanEff S st 19,scanEff S st 20) =
    (match lookV st q with | some v => ([true],[v.1],v.2) | none => ([],[],[])) at hs
  have hlen := lookV_len Be st q he
  cases hv : lookV st q with
  | none =>
    rw [hv] at hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨h18,h19,h20⟩ := hs
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro j (rfl|rfl|rfl) <;> simp [h18,h19,h20])]
    simp [resultWord,h18,h19,h20,h41]
  | some v =>
    rw [hv] at hs hlen
    change v.2.length < Be + 1 at hlen
    simp only [Prod.mk.injEq] at hs
    obtain ⟨h18,h19,h20⟩ := hs
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro j (rfl|rfl|rfl) <;> simp [h18,h19,h20] <;> omega)]
    simp [resultWord,h18,h19,h20,h41]

theorem cost_lookupM (Be cap B : ℕ) :
    (lookupM Be cap B).cost ≤ KM * (B + 2*(8*(B+1)+2) +
      (cap*(32*Be+25)+1 + (3*(5*(Be+1)+2)+1)) + 2)^2 := by
  apply (cost_parseM_le _ (lf_bodyP Be cap) _ _).trans
  simp [bodyP,pcount,pcount_scanL,pcount_frmL]
def tagged (st : NTab (Bool × List Bool)) : VTable := st.map fun e => (encodeTuple e.1,e.2)

theorem look_tagged (st : NTab (Bool × List Bool)) (xs : List (List Bool)) :
    lookV (tagged st) (encodeTuple xs) = lookN st xs := by
  unfold lookV tagged lookN
  simp [List.find?_map,Function.comp_def,encodeTuple_injective.eq_iff,Option.map_map]

theorem length_tableWord (Be : ℕ) (st : VTable) (he : ∀ e ∈ st, EntOK Be e) :
    (tableWord st).length ≤ st.length*(2*Be+1) := by
  induction st with
  | nil => simp [tableWord,encodeTuple_nil]
  | cons e st ih =>
    have hb : (encE e).length < Be := he e (by simp)
    have ht := ih (fun z hz => he z (List.mem_cons_of_mem _ hz))
    change (MultiTapeTM.frame (encE e) ++ tableWord st).length ≤ (st.length+1)*(2*Be+1)
    rw [List.length_append,length_frame,Nat.add_mul]
    omega

theorem run_node_lookup (Be cap B : ℕ) (st : NTab (Bool × List Bool)) (xs : List (List Bool))
    (hc : st.length ≤ cap) (he : ∀ e ∈ tagged st, EntOK Be e)
    (hB : (encodeTuple [encodeTuple xs,tableWord (tagged st)]).length ≤ B) :
    (lookupM Be cap B).run (encodeTuple [encodeTuple xs,tableWord (tagged st)]) =
      PMF.pure (resultWord (lookN st xs)) := by
  rw [run_lookupM _ _ _ _ _ (by simpa [tagged] using hc) he hB,look_tagged]

end Foundations.Cascade.RedLookup

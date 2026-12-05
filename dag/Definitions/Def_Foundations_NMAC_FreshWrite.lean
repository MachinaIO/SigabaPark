import Definitions.Def_Foundations_NMAC_FreshTable

/-! # Writing a lazy sample and its lookup entry to the simulation tapes -/
namespace Foundations.NMAC.FreshTable
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM Foundations.GGM

def room (p : PrefixFreePRF.Params) (N L : ℕ) :=
  100*(bound p N + L + p.outLen + N + 2)

def newState (q v c ks rem : List Bool) :=
  encodeTuple [c ++ MultiTapeTM.frame (encE (q,false,v)), ks ++ MultiTapeTM.frame q, rem.tail]

def writeP (B : ℕ) : Prog 42 :=
  .prim (.copy 26 10) ⨾ .prim (.copy 27 38) ⨾ .prim (.snoc 28 false) ⨾
  frmL 29 B [26,28,27] ⨾ frmN 11 29 B ⨾ frmN 24 10 B ⨾ .prim (.tail 25) ⨾
  frmL 39 B [11,24,25] ⨾ frmL 41 B [38,39]

theorem run_writeP (B : ℕ) (s : Store 42)
    (h0 : s 28 = []) (h1 : s 29 = []) (h2 : s 39 = []) (h3 : s 41 = [])
    (hq : (s 10).length ≤ B) (hv : (s 38).length ≤ B) (hb : 1 ≤ B)
    (hE : (encE (s 10,false,s 38)).length ≤ B)
    (hC : (s 11 ++ MultiTapeTM.frame (encE (s 10,false,s 38))).length ≤ B)
    (hK : (s 24 ++ MultiTapeTM.frame (s 10)).length ≤ B)
    (hR : (s 25).tail.length ≤ B)
    (hS : (newState (s 10) (s 38) (s 11) (s 24) (s 25)).length ≤ B) :
    run (writeP B) s 41 = encodeTuple [s 38,newState (s 10) (s 38) (s 11) (s 24) (s 25)] := by
  let e := encE (s 10,false,s 38)
  let c := s 11 ++ MultiTapeTM.frame e
  let ks := s 24 ++ MultiTapeTM.frame (s 10)
  let ns := newState (s 10) (s 38) (s 11) (s 24) (s 25)
  unfold writeP
  simp only [run_seq,run_prim]
  generalize hT : Prim.apply (.snoc (28 : Fin 42) false) _ = t
  have ht (i : Fin 42) : t i = if i = 28 then [false] else if i = 27 then s 38 else
      if i = 26 then s 10 else s i := by simp [← hT,Prim.apply,Function.update_apply,h0]
  rw [run_frmL_full 29 _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl|rfl) <;> simp [ht,hq,hv,hb])]
  generalize hU : Function.update _ (29 : Fin 42) _ = u
  have hu29 : u 29 = e := by simp [← hU,ht,h1,e,encE]
  have hu (i : Fin 42) (hi : i.val ≤ 25 ∨ 29 < i.val) : u i = s i := by
    have hn : i ≠ 29 := by intro h; subst h; omega
    rw [← hU,Function.update_of_ne hn,clrL_apply_of_not_mem _ _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro (rfl|rfl|rfl) <;> omega),ht]
    split_ifs <;> subst_vars <;> simp_all
  rw [run_frmN (o := 11) (a := 29) (by decide) B _ (by rw [hu29]; exact hE),
    run_frmN (o := 24) (a := 10) (by decide) B _ (by simp [hu 10 (by decide),hq])]
  generalize hV : Prim.apply (.tail (25 : Fin 42)) _ = v
  have h11 : v 11 = c := by simp [← hV,Prim.apply,hu29,hu 11 (by decide),c]
  have h24 : v 24 = ks := by simp [← hV,Prim.apply,hu 24 (by decide),hu 10 (by decide),ks]
  have h25 : v 25 = (s 25).tail := by simp [← hV,Prim.apply,hu 25 (by decide)]
  have h38 : v 38 = s 38 := by simp [← hV,Prim.apply,hu 38 (by decide)]
  have h39 : v 39 = [] := by simp [← hV,Prim.apply,hu 39 (by decide),h2]
  have h41 : v 41 = [] := by simp [← hV,Prim.apply,hu 41 (by decide),h3]
  rw [run_frmL_full 39 _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl|rfl)
    · rw [h11]; exact hC
    · rw [h24]; exact hK
    · rw [h25]; exact hR)]
  generalize hZ : Function.update _ (39 : Fin 42) _ = z
  have hz39 : z 39 = ns := by simp [← hZ,h39,h11,h24,h25,ns,newState,c,ks,e]
  have hz38 : z 38 = s 38 := by simp [← hZ,clrL,h38]
  have hz41 : z 41 = [] := by simp [← hZ,clrL,h41]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro i (rfl|rfl) <;> simp [hz38,hz39,hv,ns,hS])]
  simp [hz38,hz39,hz41,ns]

theorem write_lf (B : ℕ) : (writeP B).LoopFree :=
  ⟨trivial,trivial,trivial,lf_frmL ..,lf_frmN ..,lf_frmN ..,trivial,lf_frmL ..,lf_frmL ..⟩

theorem write_cf (B : ℕ) : (writeP B).CoinFree := by
  unfold writeP
  repeat' first | exact cf_frmL .. | exact cf_frmN .. | rfl | apply EtMR.cf_seq2

theorem write_count (B : ℕ) : pcount (writeP B) = 50*B+27 := by
  simp [writeP,pcount,pcount_frmN,pcount_frmL]; ring

end Foundations.NMAC.FreshTable

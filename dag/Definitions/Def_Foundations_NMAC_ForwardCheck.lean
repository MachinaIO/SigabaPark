import Definitions.Def_Foundations_NMAC_QueryCheck
import Definitions.Def_Foundations_NMAC_ForwardKey

/-! # Preparing a checked cascade call on tape

The first output field is a cascade request with an empty tag. The remaining
fields retain the private key and the invalid-query flag for the host call. -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM QueryCheck

def arrange (B : ℕ) : Prog 42 :=
  .ifBlank 9 (.prim (.copy 6 1)) (.prim (.clear 6)) ⨾
  .prim (.copy 7 2) ⨾ frmL 8 B [5,7,6] ⨾ frmL 41 (4*B+4) [8,2,9]

def checkCall (n m B : ℕ) : Prog 42 :=
  .prim (.copy 3 1) ⨾ checkP n m ⨾ arrange B

noncomputable def checkMachine (n m B : ℕ) := parseM keyRegs (checkCall n m B) (B+1) B

def checked (q a : List Bool) (v : Bool) :=
  encodeTuple [encodeTuple [[],a,if v then q else []],a,if v then [] else [true]]

private theorem arrange_law (B : ℕ) (s : Store 42) (q a flag msg : List Bool)
    (h2 : s 2 = a) (h5 : s 5 = []) (h8 : s 8 = []) (h9 : s 9 = flag) (h41 : s 41 = [])
    (hmsg : (if s 9 = [] then s 1 else []) = msg) (hm : msg.length ≤ B)
    (ha : a.length ≤ B) (hf : flag.length ≤ 1) :
    run (arrange B) s 41 = encodeTuple [encodeTuple [[],a,msg],a,flag] := by
  let t := Function.update (Function.update s 6 msg) 7 a
  have ht : run (.prim (.copy 7 2)) (run (.ifBlank 9 (.prim (.copy 6 1)) (.prim (.clear 6))) s) = t := by
    rw [run_ifBlank]
    split <;> rename_i h <;> simp_all [run_prim,Prim.apply,t]
  have ht5 : t 5 = [] := h5
  have ht7 : t 7 = a := rfl
  have ht6 : t 6 = msg := rfl
  have ht8 : t 8 = [] := h8
  have hlim : ∀ i ∈ ([5,7,6] : List (Fin 42)), (t i).length ≤ B := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl|rfl) <;> simp_all
  let u := Function.update (clrL t [5,7,6]) 8 (encodeTuple [[],a,msg])
  have hu : run (frmL 8 B [5,7,6]) t = u := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) hlim]
    simp [u,ht8,ht7,ht6,ht5]
  have hu8 : u 8 = encodeTuple [[],a,msg] := rfl
  have hu2 : u 2 = a := h2
  have hu9 : u 9 = flag := h9
  have hu41 : u 41 = [] := h41
  have hb : (encodeTuple [[],a,msg]).length ≤ 4*B+4 := by rw [PRFMAC.length_three]; simp; omega
  have hlim' : ∀ i ∈ ([8,2,9] : List (Fin 42)), (u i).length ≤ 4*B+4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl|rfl) <;> simp only [hu8,hu2,hu9] <;> omega
  rw [arrange,run_seq,run_seq,ht,run_seq,hu,run_frmL _ _ _ _ (by decide) (by decide) hlim']
  simp [hu41,hu8,hu2,hu9]

theorem check_law (q a : List Bool) (n m B : ℕ) (hq : q.length ≤ B) (ha : a.length ≤ B) :
    run (checkCall n m B) (ld keyRegs [q,a]) 41 = checked q a (valid n m q) := by
  let s := ld keyRegs [q,a]
  have hc : run (.prim (.copy 3 1)) s = view s (some q) := by
    funext i
    by_cases h : i = 9 <;> simp [s,run_prim,Prim.apply,view,ld,keyRegs,updApp,Function.update_apply,h]
    <;> split_ifs <;> simp_all
  change run (checkCall n m B) s 41 = _
  rw [checkCall,run_seq,hc,run_seq,run_checkP]
  cases hv : valid n m q <;> simp only [Option.any_some,hv,Bool.false_eq_true,if_false,if_true,checked]
  · exact arrange_law B _ q a [true] [] rfl rfl rfl rfl rfl rfl (by simp) ha (by decide)
  · exact arrange_law B _ q a [] q rfl rfl rfl rfl rfl rfl hq ha (by decide)

theorem checkCall_lf (n m B : ℕ) : (checkCall n m B).LoopFree :=
  ⟨trivial,check_lf ..,⟨trivial,trivial⟩,trivial,lf_frmL ..,lf_frmL ..⟩

theorem checkCall_cf (n m B : ℕ) : (checkCall n m B).CoinFree := by
  exact EtMR.cf_seq2 rfl (EtMR.cf_seq2 (check_cf ..) (EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl
    (EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)))))

theorem run_checkMachine (q a : List Bool) (n m B : ℕ) (h : (encodeTuple [q,a]).length ≤ B) :
    (checkMachine n m B).run (encodeTuple [q,a]) = PMF.pure (checked q a (valid n m q)) := by
  have hl := h
  rw [PRFMAC.length_two] at hl
  rw [checkMachine,run_parseM _ (by unfold Reserved keyRegs; decide) _ (checkCall_lf ..)
    (checkCall_cf ..) _ _ _ rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]
                                    rintro w (rfl|rfl) <;> omega) h,check_law _ _ _ _ _ (by omega) (by omega)]

theorem cost_checkMachine (n m B : ℕ) : (checkMachine n m B).cost ≤
    KM*(B+2*(8*(B+1)+2)+m*(10*n+11)+3*(5*B+2)+3*(5*(4*B+4)+2)+20)^2 := by
  apply (cost_parseM_le keyRegs (checkCall_lf n m B) (B+1) B).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [checkCall,arrange,keyRegs,pcount,pcount_frmL,check_count]
  <;> omega
end Foundations.NMAC.Forward

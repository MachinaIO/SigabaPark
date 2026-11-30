import Definitions.Def_Foundations_Cascade_CacheLookup

/-! # Writing one entry of an insertion-ordered cascade cache

On a hit, replace the first matching record and copy the remaining encoded
suffix. On a miss, append the new record after the last old one. Preserving
order makes the next newly allocated node's ordinal the cache length.
-/
namespace Foundations.Cascade.CacheWrite
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM
open GGM GGMHM RedLookup

abbrev Entry := List Bool × (Bool × List Bool)
def put (v : Entry) : VTable → VTable
  | [] => [v]
  | e::es => if e.1=v.1 then v::es else e::put v es

def first (B : ℕ) : Prog 42 :=
  rdN 13 12 8 B ⨾ .prim (.copy 14 13) ⨾ rdN 15 14 8 B ⨾ .prim (.eq 15 10 16)

def write (B L : ℕ) : ℕ → Prog 42
  | 0 => frmN 41 24 B
  | t+1 => .ifBlank 12 (frmN 41 24 B)
      (first B ⨾ .ifBit 16 (frmN 41 24 B ⨾ mvL 41 12 L)
        (frmN 41 13 B ⨾ .prim (.clear 15) ⨾ write B L t))

theorem run_first (B : ℕ) (s : Store 42) (e : Entry) (es : VTable)
    (h : s 12 = tableWord (e::es)) (h8 : s 8 = []) (h13 : s 13 = []) (h15 : s 15 = [])
    (hb : EntOK B e) :
    run (first B) s = Function.update (Function.update (Function.update (Function.update
      (Function.update s 12 (tableWord es)) 13 (encE e)) 14 (encodeTuple [[e.2.1],e.2.2]))
      15 e.1) 16 [decide (e.1=s 10)] := by
  have hk : e.1.length < B := by
    unfold EntOK encE at hb
    rw [PRFMAC.length_three] at hb
    omega
  rw [first,run_seq,run_rdN (by decide) (by decide) (by decide) (encE e) (tableWord es) B s
    (by simpa [tableWord,encodeTuple_cons] using h) h8 hb,run_seq,run_prim,run_seq,
    run_rdN (by decide) (by decide) (by decide) e.1 (encodeTuple [[e.2.1],e.2.2]) B _
      (by simp [Prim.apply,h13,encE,encodeTuple_cons]) (by simp [Prim.apply,h8]) hk,run_prim]
  funext j
  simp [Prim.apply,Function.update_apply,h13,h15]
  split_ifs <;> simp_all

theorem run_write (B L t : ℕ) (v : Entry) (es : VTable) (s : Store 42)
    (hk : s 10 = v.1) (ht : s 12 = tableWord es) (hv : s 24 = encE v)
    (h8 : s 8 = []) (h13 : s 13 = []) (h15 : s 15 = [])
    (hn : es.length ≤ t) (hl : (tableWord es).length ≤ L)
    (hnew : EntOK B v) (he : ∀ e∈es,EntOK B e) :
    run (write B L t) s 41 = s 41 ++ tableWord (put v es) := by
  induction t generalizing es s with
  | zero =>
    obtain rfl : es = [] := List.length_eq_zero_iff.mp (by omega)
    rw [write,run_frmN (by decide) _ _ (by rw [hv];exact hnew.le)]
    simp [hv,put,tableWord,encodeTuple_cons,encodeTuple_nil]
  | succ t ih =>
    cases es with
    | nil =>
      rw [write,run_ifBlank,if_pos (by simpa [tableWord,encodeTuple_nil] using ht),
        run_frmN (by decide) _ _ (by rw [hv];exact hnew.le)]
      simp [hv,put,tableWord,encodeTuple_cons,encodeTuple_nil]
    | cons e es =>
      have hE := he e (by simp)
      have heq : tableWord (e::es) = frame (encE e) ++ tableWord es := rfl
      have hrest : (tableWord es).length ≤ L := by rw [heq,List.length_append] at hl;omega
      rw [write,run_ifBlank,if_neg (by simp [ht,heq,frame]),run_seq,
        run_first _ s e es ht h8 h13 h15 hE,run_ifBit]
      by_cases hh : e.1=v.1
      · simp only [Function.update_self,hk,hh,decide_true,hd_cons,ite_true,run_seq]
        rw [run_frmN (by decide) _ _ (by simpa [hv] using hnew.le),run_mvL (by decide)]
        simp [put,hh,tableWord,encodeTuple_cons,hv,List.append_assoc]
        exact hrest
      · simp only [Function.update_self,hk,decide_eq_false hh,hd_cons,Bool.false_eq_true,ite_false,run_seq]
        rw [run_frmN (by decide) _ _ (by simpa using hE.le),run_prim]
        rw [ih es _ (by simp [Prim.apply,hk]) (by simp [Prim.apply]) (by simp [Prim.apply,hv])
          (by simp [Prim.apply,h8]) (by simp [Prim.apply]) (by simp [Prim.apply]) (by simpa using hn)
          hrest (fun z hz => he z (by simp [hz]))]
        simp [Prim.apply,put,hh,tableWord,encodeTuple_cons,List.append_assoc]

theorem lf_write (B L t : ℕ) : (write B L t).LoopFree := by
  induction t with
  | zero => exact lf_frmN ..
  | succ t ih => exact ⟨lf_frmN ..,⟨lf_rdN ..,trivial,lf_rdN ..,trivial⟩,
      ⟨lf_frmN ..,lf_mvL ..⟩,lf_frmN ..,trivial,ih⟩

theorem cf_write (B L t : ℕ) : (write B L t).CoinFree := by
  induction t with
  | zero => exact cf_frmN ..
  | succ t ih =>
    have h1 := cf_frmN (41 : Fin 42) 24 B
    have h2 := cf_frmN (41 : Fin 42) 13 B
    have h3 := cf_mvL (41 : Fin 42) 12 L
    have h4 := cf_rdN (13 : Fin 42) 12 8 B
    have h5 := cf_rdN (15 : Fin 42) 14 8 B
    simp_all [write,first,Prog.CoinFree,Prog.coinFreeB]

def costPer (B L : ℕ) := pcount (first B)+3*(5*B+2)+(2*L+1)+3

theorem count_write (B L t : ℕ) : pcount (write B L t) = t*costPer B L+(5*B+2) := by
  induction t with
  | zero => simp [write,pcount_frmN]
  | succ t ih => simp only [write,pcount,pcount_frmN,pcount_mvL,ih,costPer];ring

noncomputable def machine (B L t N : ℕ) :=
  parseM [10,24,12] (write B L t) (N+1) N

theorem run_machine (B L t N : ℕ) (v : Entry) (es : VTable)
    (hn : es.length ≤ t) (hl : (tableWord es).length ≤ L)
    (hv : EntOK B v) (he : ∀ e∈es,EntOK B e)
    (hi : (encodeTuple [v.1,encE v,tableWord es]).length ≤ N) :
    (machine B L t N).run (encodeTuple [v.1,encE v,tableWord es]) =
      PMF.pure (tableWord (put v es)) := by
  have hsize := hi
  rw [PRFMAC.length_three] at hsize
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (lf_write ..) (cf_write ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro w (rfl|rfl|rfl) <;> omega) hi,
    run_write _ _ _ v es _ rfl rfl rfl rfl rfl rfl hn hl hv he]
  rfl

theorem cost_machine (B L t N : ℕ) : (machine B L t N).cost ≤ GGMHM.KM *
    (N+3*(8*(N+1)+2)+(t*(2*(8*B+2)+2+3*(5*B+2)+(2*L+1)+3)+(5*B+2))+2)^2 := by
  apply (cost_parseM_le _ (lf_write B L t) _ _).trans
  simp [count_write,costPer,first,pcount,pcount_rdN]
  apply le_of_eq; ring

end Foundations.Cascade.CacheWrite

import Definitions.Def_Foundations_GuardedPrefixTape
import Definitions.Def_Foundations_HashSign_HKits

/-! # Compare an encoded request against the entire guarded-prefix history -/
namespace Foundations.GuardedPrefixHistory
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open GuardedPrefixTape (W)
open MaskedLastPrefix (related)

def words (s : List (W × W)) := s.flatMap (fun v => [v.1,v.2])
def history (s : List (W × W)) := encodeTuple (words s)
def bad (q e : W) (s : List (W × W)) := ∃ z ∈ s,q≠z.1 ∧ related e z.2
open Classical in
noncomputable def bit (q e : W) (s : List (W × W)) := decide (bad q e s)

def read (B : ℕ) : Prog 42 :=
  .prim (.clear 11) ⨾ rdN 11 10 39 B ⨾ .prim (.clear 12) ⨾ rdN 12 10 39 B ⨾ .prim (.eq 11 9 17)
def test (B : ℕ) : Prog 42 := .ifBit 17 (putW 41 [false])
  (.prim (.copy 13 8) ⨾ .prim (.copy 14 12) ⨾ GuardedPrefixTape.scan B)
def scan (B : ℕ) : ℕ → Prog 42
  | 0 => putW 41 [false]
  | t+1 => .ifBlank 10 (putW 41 [false]) (read B ⨾ test B ⨾ .ifBit 41 (Prog.nop 41) (scan B t))

theorem flags (B t : ℕ) : (scan B t).LoopFree ∧ (scan B t).CoinFree := by
  have cf := (GuardedPrefixTape.flags B).2
  have rd := cf_rdN (11:Fin 42) 10 39 B
  have rd' := cf_rdN (12:Fin 42) 10 39 B
  have f := coinFree_putW (41:Fin 42) [false]
  simp only [CoinFree] at cf rd rd' f
  induction t with
  | zero => exact ⟨loopFree_putW ..,f⟩
  | succ t ih =>
    have next : (scan B t).coinFreeB=true := ih.2
    simp [scan,read,test,CoinFree,coinFreeB,LoopFree,Prog.nop,lf_rdN,loopFree_putW,rd,rd',f,cf,
      (GuardedPrefixTape.flags B).1,ih.1,next]

theorem read_run (B : ℕ) (q a b : W) (xs : List (W × W)) (s : Store 42)
    (hq : s 9=q) (hh : s 10=history ((a,b)::xs)) (hz : s 39=[]) (ha : a.length<B) (hb : b.length<B) :
    let v := (read B).run s
    v 8=s 8 ∧ v 9=q ∧ v 10=history xs ∧ v 12=b ∧ v 17=[decide (a=q)] ∧ v 39=[] := by
  have hh' : s 10=MultiTapeTM.frame a++(MultiTapeTM.frame b++history xs) := by
    simpa [history,words,encodeTuple_cons] using hh
  simp only [read,run_seq,run_prim]
  rw [run_rdN (o:=11) (by decide) (by decide) (by decide) a (MultiTapeTM.frame b++history xs) B _
    (by simpa [Prim.apply] using hh') (by simpa [Prim.apply] using hz) ha]
  rw [run_rdN (o:=12) (by decide) (by decide) (by decide) b (history xs) B _
    (by simp [Prim.apply]) (by simp [Prim.apply,hz]) hb]
  simp [Prim.apply,hq,hz]

theorem run (B t : ℕ) (q e : W) (xs : List (W × W)) (s : Store 42)
    (hq : s 9=q) (he : s 8=e) (hh : s 10=history xs) (hz : s 39=[])
    (ht : xs.length≤t) (hw : ∀ z ∈ xs,z.1.length<B ∧ z.2.length<B) :
    (scan B t).run s 41=[bit q e xs] := by
  classical
  induction t generalizing s xs with
  | zero =>
    obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [scan,run_putW,bit,bad]
  | succ t ih =>
    cases xs with
    | nil => simp [scan,run_ifBlank,hh,history,words,encodeTuple_nil,run_putW,bit,bad]
    | cons z xs =>
      rcases z with ⟨a,b⟩
      have hh' : s 10≠[] := by rw [hh];simp [history,words,encodeTuple_cons,MultiTapeTM.frame]
      let v := (read B).run s
      let u := (test B).run v
      have hb := hw (a,b) (by simp)
      obtain ⟨v8,v9,v10,v12,v17,v39⟩ := read_run B q a b xs s hq hh hz hb.1 hb.2
      change v 8=s 8 at v8
      change v 9=q at v9
      change v 10=history xs at v10
      change v 12=b at v12
      change v 17=[decide (a=q)] at v17
      change v 39=[] at v39
      have ueq : u 41=[decide (q≠a ∧ related e b)] ∧
          u 8=e ∧ u 9=q ∧ u 10=history xs ∧ u 39=[] := by
        by_cases same : a=q
        · simp [u,test,run_ifBit,v17,same,hd,run_putW,v8,he,v9,v10,v39]
        · let w := Function.update (Function.update v 13 (v 8)) 14 (v 12)
          have cc := GuardedPrefixTape.run B w e b (by simp [w,v8,he]) (by simp [w,v12]) ((min_le_right _ _).trans (Nat.le_of_lt hb.2))
          have no : decide (a=q)=false := decide_eq_false same
          have eq : u=(GuardedPrefixTape.scan B).run w := by simp [u,test,run_ifBit,v17,no,hd,run_prim,Prim.apply,w]
          rw [eq]
          simp only [cc.1,cc.2 8 (by decide),cc.2 9 (by decide),cc.2 10 (by decide),cc.2 39 (by decide)]
          simp [w,v8,he,v9,v10,v39,Ne.symm same]
      rw [scan,run_ifBlank,if_neg hh',run_seq,run_seq,run_ifBit]
      change ((if hd (u 41) then _ else _) : Store 42) 41=_
      simp only [show (test B).run ((read B).run s)=u from rfl]
      rw [ueq.1]
      by_cases h : q≠a ∧ related e b
      · simp [h,hd,run_nop,ueq.1,bit,bad]
      · simp only [decide_eq_false h,show hd [false]=false from rfl,Bool.false_eq_true,ite_false]
        rw [ih xs u ueq.2.2.1 ueq.2.1 ueq.2.2.2.1 ueq.2.2.2.2 (by simpa using ht) (fun z hz => hw _ (List.mem_cons_of_mem _ hz))]
        simp [bit,bad,h]

end Foundations.GuardedPrefixHistory

import Definitions.Def_Foundations_DistinctECBPairGate

namespace Foundations.DistinctECBDispatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP EtMM EtMR ElGamalM
open DistinctECBAdmission DistinctECB.Game PRFOutputBlocks
open DistinctECBPairGate (W selected selectWord)

def cap (n L : ℕ) := 4*(L*n)+2
def mark (used : Bool) : W := if used then [] else [true]
def entry (done : Bool) (o : Option W) := if done then CBCR.VR [true] [] [] [] else
  match o with
  | none => CBCR.VR [] [] [] []
  | some x => CBCR.VR (true::x) x [] []

theorem valid_length (n L : ℕ) (hn : 0<n) (w : W) (h : valid n L w=true) : w.length ≤ L*n := by
  obtain ⟨xs,rfl,hl,hw,_⟩ := (domain _ _ hn w).mp h
  rw [CBC.length_flatten_of n xs hw]
  exact Nat.mul_le_mul_right _ hl

theorem size (n L : ℕ) (hn : 0<n) (b : Bool) (q w : W) (h : selected n L b q=some w) : q.length≤cap n L := by
  obtain ⟨x,y,rfl⟩ := DistinctECBPairGate.decode h
  rw [DistinctECBPairGate.wire n L hn] at h
  split at h
  next v =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at v
    have hx := valid_length _ _ hn x v.1.1
    have hy := valid_length _ _ hn y v.1.2
    simp [cap,encodeTuple_cons,encodeTuple_nil,length_frame];omega
  next => contradiction

theorem truncated (n L : ℕ) (hn : 0<n) (b : Bool) (q : W) :
    selected n L b (q.take (cap n L+1))=selected n L b q := by
  by_cases h : q.length≤cap n L
  · rw [List.take_of_length_le (by omega)]
  · cases h₁ : selected n L b q with
    | some w => exact False.elim (h (size n L hn b q w h₁))
    | none =>
      cases h₂ : selected n L b (q.take (cap n L+1)) with
      | none => rfl
      | some w => have e := size n L hn b _ _ h₂;rw [List.length_take] at e;omega

def reject (used : Bool) : Prog 42 :=
  putW 2 [true] ⨾ putW 30 (if used then [true] else []) ⨾ keepP [2,30]
def accept (b : Bool) : Prog 42 := .prim (.copy 31 (if b then 17 else 16)) ⨾
  .prim (.copy 30 31) ⨾ .prim (.cons 30 true) ⨾ putW 2 [true] ⨾ keepP [2,30,31]
def init (n L : ℕ) (b : Bool) : Prog 42 :=
  .ifBlank 2 (reject true) (.prim (.copy 14 39) ⨾ pairP (cap n L+2) ⨾
    .ifBit 23 (DistinctECBPairGate.test n L ⨾ .ifBit 41 (accept b) (reject false)) (reject false))

theorem reject_run (used : Bool) (s : Store 42) :
    (reject used).run s=CBCR.VR (if used then [true] else []) [] [] [] := by
  funext i
  simp only [reject,run_seq,run_putW,run_keepP,CBCR.VR_apply]
  split_ifs <;> simp_all [Function.update_apply]

theorem accept_run (b : Bool) (s : Store 42) :
    (accept b).run s=CBCR.VR (true::selectWord b (s 16) (s 17)) (selectWord b (s 16) (s 17)) [] [] := by
  funext i
  cases b <;> simp only [accept,run_seq,run_prim,Prim.apply,run_putW,run_keepP,CBCR.VR_apply,selectWord,
    Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> simp_all [Function.update_apply]

def start (n L : ℕ) (q : W) (done : Bool) := Function.update (lv [] (mark done)) 39 (q.take (cap n L+1))

theorem init_run (n L : ℕ) (hn : 0<n) (b done : Bool) (q : W) :
    (init n L b).run (start n L q done)=entry done (selected n L b q) := by
  cases done with
  | true => simp [init,run_ifBlank,start,mark,lv,reject_run,entry]
  | false =>
    let z := q.take (cap n L+1)
    let s := Function.update (start n L q false) 14 z
    let t := (pairP (cap n L+2)).run s
    have ht := run_pairP (cap n L+2) s (by simp [s,start,lv]) (by simp [s,start,lv])
      (by simp [s,start,lv]) (by simp [s,start,lv])
    have flag : t 23=[decide (z=encodeTuple [t 16,t 17])] := by
      simpa only [s,Function.update_self,encodeTuple_cons,encodeTuple_nil,List.append_nil,t] using ht.2.2.1
    have length_z : z.length<cap n L+2 := by simp [z]
    rw [←truncated n L hn b q]
    change (init n L b).run (start n L q false)=entry false (selected n L b z)
    rw [init,run_ifBlank,if_neg (by simp [start,lv,mark]),run_seq,run_prim,run_seq]
    change (.ifBit 23 _ _ : Prog 42).run t=_
    rw [run_ifBit,flag]
    by_cases he : z=encodeTuple [t 16,t 17]
    · have out := congrArg (selected n L b) he
      rw [DistinctECBPairGate.wire n L hn] at out
      simp only [he,decide_true,hd,List.headD_cons,ite_true,run_seq,run_ifBit,DistinctECBPairGate.test_law]
      rw [DistinctECBPairGate.wire n L hn b]
      cases h : valid n L (t 16) && valid n L (t 17) && decide ((t 16).length=(t 17).length) <;>
        simp [hd,entry,accept_run,reject_run,DistinctECBPairGate.test_keep _ _ _ 16 (by decide),
          DistinctECBPairGate.test_keep _ _ _ 17 (by decide)]
    · have no : selected n L b z=none := by
        cases h : selected n L b z with
        | none => rfl
        | some w =>
          obtain ⟨x,y,e⟩ := DistinctECBPairGate.decode h
          have lens := length_z
          rw [e] at lens
          simp [encodeTuple_cons,encodeTuple_nil,length_frame] at lens
          have hparts := ht.2.2.2 x y (by simpa [s,encodeTuple_cons,encodeTuple_nil] using e) (by omega) (by omega)
          exact False.elim (he (by change z=encodeTuple [(pairP _).run s 16,(pairP _).run s 17];rw [hparts.1,hparts.2];exact e))
      simp [he,hd,no,entry,reject_run]

theorem flags (n L : ℕ) (b : Bool) : (init n L b).LoopFree ∧ (init n L b).CoinFree := by
  have rej (d : Bool) : (reject d).LoopFree ∧ (reject d).CoinFree :=
    ⟨⟨loopFree_putW ..,loopFree_putW ..,lf_keepP ..⟩,cf_seq2 (coinFree_putW ..) (cf_seq2 (coinFree_putW ..) (cf_keepP ..))⟩
  have acc : (accept b).LoopFree ∧ (accept b).CoinFree :=
    ⟨⟨trivial,trivial,trivial,loopFree_putW ..,lf_keepP ..⟩,cf_seq2 rfl (cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (coinFree_putW ..) (cf_keepP ..))))⟩
  have t := DistinctECBPairGate.flags n L
  have f := cf_pairP (cap n L+2)
  have r := rej false
  have u := rej true
  simp only [CoinFree] at *
  simp [init,LoopFree,coinFreeB,r.1,r.2,u.1,u.2,t.1,t.2,f,lf_pairP,acc.1,acc.2]

end Foundations.DistinctECBDispatch

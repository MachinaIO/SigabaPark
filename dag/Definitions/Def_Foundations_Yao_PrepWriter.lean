import Definitions.Def_Foundations_Yao_QueryBytes
import Definitions.Def_Foundations_Yao_HybridRecords

/-! Compositional serialization into nested bit frames. Programs append on
tape 41, read any of forty immutable input tapes and restore their scratch tape. -/
namespace Foundations.Yao.PrepWriter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP QueryBytes

abbrev Word := List Bool
abbrev Env := Fin 40 → Word
def port (r : Fin 40) : Fin 42 := ⟨r.val,by omega⟩
theorem ne40 (r : Fin 40) : port r ≠ 40 := by intro h;have := congrArg Fin.val h;dsimp [port] at this;omega
theorem ne41 (r : Fin 40) : port r ≠ 41 := by intro h;have := congrArg Fin.val h;dsimp [port] at this;omega
def env (s : Store 42) : Env := fun r => s (port r)
def put (s : Store 42) (w : Word) := Function.update s (41 : Fin 42) (s 41 ++ w)
theorem env_put (s : Store 42) (w : Word) : env (put s w) = env s := by funext r;simp [env,put,ne41]
theorem put_put (s : Store 42) (a b : Word) : put (put s a) b = put s (a++b) := by simp [put,List.append_assoc,Function.update_idem]

structure Writer where
  value : Env → Word
  bound : ℕ
  code : ℕ → Prog 42
  run_code : ∀ d s, s 40 = [] → run (code d) s = put s (enc d (value (env s)))
  lf : ∀ d, (code d).LoopFree
  cf : ∀ d, (code d).CoinFree
  count : ∀ d, pcount (code d) ≤ (2^d+1)*bound

theorem len_cell (d : ℕ) (b : Bool) : (cell d b).length = 2^d := by
  have h : 0 < 2^d := by positivity
  simp only [cell,List.length_append,List.length_replicate,List.length_singleton];omega

theorem len_enc (d : ℕ) (w : Word) : (enc d w).length = 2^d*w.length := by
  induction w with
  | nil => simp [enc]
  | cons b bs ih =>
    change (cell d b ++ enc d bs).length = _
    simp [len_cell,ih,Nat.mul_add,Nat.add_comm]

def lit (w : Word) : Writer where
  value := fun _ => w
  bound := w.length+1
  code := fun d => NumberKit.emitW 41 (enc d w)
  run_code := fun _ _ _ => NumberKit.run_emitW ..
  lf := fun _ => DHM.lf_emitW ..
  cf := fun _ => NumberKit.coinFree_emitW ..
  count := fun d => by rw [DHM.pcount_emitW,len_enc]; nlinarith [Nat.zero_le (2^d)]

def cat (a b : Writer) : Writer where
  value := fun e => a.value e ++ b.value e
  bound := a.bound+b.bound
  code := fun d => a.code d ⨾ b.code d
  run_code := by
    intro d s hs;rw [run_seq,a.run_code _ _ hs,b.run_code _ _ (by simp [put,hs]),env_put,put_put,enc_append]
  lf := fun d => ⟨a.lf d,b.lf d⟩
  cf := fun d => Bool.and_eq_true_iff.mpr ⟨a.cf d,b.cf d⟩
  count := fun d => (Nat.add_le_add (a.count d) (b.count d)).trans_eq (Nat.mul_add ..).symm

def framed (a : Writer) : Writer where
  value := fun e => Turing.MultiTapeTM.frame (a.value e)
  bound := 2*a.bound+1
  code := fun d => a.code (d+1) ⨾ NumberKit.emitW 41 (mark d)
  run_code := by
    intro d s hs;rw [run_seq,a.run_code _ _ hs,NumberKit.run_emitW,enc_frame,← put_put];rfl
  lf := fun d => ⟨a.lf _,DHM.lf_emitW ..⟩
  cf := fun d => Bool.and_eq_true_iff.mpr ⟨a.cf _,NumberKit.coinFree_emitW ..⟩
  count := by
    intro d
    change pcount (a.code (d+1))+_ ≤ _
    rw [DHM.pcount_emitW,mark,len_cell]
    have h := a.count (d+1)
    rw [pow_succ] at h;nlinarith [Nat.zero_le a.bound]

def tuple : List Writer → Writer
  | [] => lit []
  | a::as => cat (framed a) (tuple as)

theorem value_tuple (ws : List Writer) (e : Env) : (tuple ws).value e = encodeTuple (ws.map (fun w => w.value e)) := by
  induction ws with
  | nil => rfl
  | cons a as ih => exact congrArg (_ ++ ·) ih

def test (r : Fin 40) (off : ℕ) (a b : Writer) : Writer where
  value := fun e => if hd ((e r).drop off) then a.value e else b.value e
  bound := off+5+a.bound+b.bound
  code := fun d => .prim (.copy 40 (port r)) ⨾ dropL 40 off ⨾
    .ifBit 40 (.prim (.clear 40) ⨾ a.code d) (.prim (.clear 40) ⨾ b.code d)
  run_code := by
    intro d s hs
    simp only [run_seq,run_prim,Prim.apply,run_dropL,Function.update_self,Function.update_idem,run_ifBit]
    have h : Function.update s (40 : Fin 42) [] = s := by rw [← hs,Function.update_eq_self]
    cases hh : hd ((s (port r)).drop off) <;> simp [hh,env,run_seq,run_prim,Prim.apply,Function.update_idem,h,a.run_code _ _ hs,b.run_code _ _ hs]
  lf := fun d => ⟨trivial,lf_dropL ..,⟨trivial,a.lf d⟩,trivial,b.lf d⟩
  cf := by intro d; have h := cf_dropL (40 : Fin 42) off; have ha := a.cf d; have hb := b.cf d
           simp_all [CoinFree,coinFreeB]
  count := by intro d; simp only [pcount,pcount_dropL]
              have ha := a.count d;have hb := b.count d
              rw [Nat.mul_add,Nat.mul_add];nlinarith [Nat.zero_le ((2^d)*(off+5))]

def copyBit (d : ℕ) : Prog 42 := .ifBit 40 (NumberKit.emitW 41 (cell d true)) (NumberKit.emitW 41 (cell d false))
def scan (d : ℕ) : ℕ → Prog 42
  | 0 => nop 40
  | n+1 => .ifBlank 40 (nop 40) (copyBit d ⨾ .prim (.tail 40) ⨾ scan d n)

theorem run_scan (d n : ℕ) (s : Store 42) : run (scan d n) s =
    Function.update (put s (enc d ((s 40).take n))) 40 ((s 40).drop n) := by
  induction n generalizing s with
  | zero => simp [scan,put,enc,Function.update_eq_self]
  | succ n ih =>
    cases h : s 40 with
    | nil =>
      have he : Function.update s 40 [] = s := by rw [← h,Function.update_eq_self]
      simp [scan,run_ifBlank,h,enc,put,Function.update_eq_self,he]
    | cons v vs =>
      have he : run (copyBit d) s = put s (cell d v) := by
        cases v <;> simp [copyBit,run_ifBit,h,NumberKit.run_emitW,put]
      rw [scan,run_ifBlank,if_neg (by simp [h]),run_seq,he,run_seq,run_prim,ih]
      funext i
      by_cases ha : i=40 <;> by_cases hb : i=41 <;> simp_all [Prim.apply,put,enc,List.append_assoc]

theorem shape_scan (d n : ℕ) : (scan d n).LoopFree ∧ (scan d n).CoinFree ∧ pcount (scan d n) =
    n*(2*(2^d+1)+4)+1 := by
  have hc (b : Bool) := NumberKit.coinFree_emitW (41 : Fin 42) (cell d b)
  induction n with
  | zero => exact ⟨trivial,rfl,by simp [scan,pcount,nop]⟩
  | succ n ih =>
    exact ⟨⟨trivial,⟨DHM.lf_emitW ..,DHM.lf_emitW ..⟩,trivial,ih.1⟩,by simp_all [scan,copyBit,CoinFree,coinFreeB,nop],
      by simp only [scan,copyBit,pcount,nop,DHM.pcount_emitW,len_cell,ih.2.2];ring⟩

def slice (r : Fin 40) (off n : ℕ) : Writer where
  value := fun e => ((e r).drop off).take n
  bound := off+6*n+5
  code := fun d => .prim (.copy 40 (port r)) ⨾ dropL 40 off ⨾ scan d n ⨾ .prim (.clear 40)
  run_code := by
    intro d s hs
    simp only [run_seq,run_prim,Prim.apply,run_dropL,run_scan]
    funext i
    by_cases ha : i=40 <;> by_cases hb : i=41 <;> simp_all [put,env]
  lf := fun d => ⟨trivial,lf_dropL ..,(shape_scan d n).1,trivial⟩
  cf := by intro d; have hh := cf_dropL (40 : Fin 42) off;have hs := (shape_scan d n).2.1
           simp_all [CoinFree,coinFreeB]
  count := by intro d; simp only [pcount,pcount_dropL,(shape_scan d n).2.2]
              nlinarith [Nat.zero_le ((2^d)*off),Nat.zero_le ((2^d)*n),Nat.zero_le (2^d)]

end Foundations.Yao.PrepWriter

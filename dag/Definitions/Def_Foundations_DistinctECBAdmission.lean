import Definitions.Def_Foundations_MultiKeyQueryTape
import Definitions.Def_Foundations_DistinctECBDomain

/-! Test a raw ECB challenge message for complete, pairwise distinct blocks. -/
namespace Foundations.DistinctECBAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM

def contains (n : ℕ) (x : List Bool) : ℕ → List Bool → Bool
  | 0,_ => false
  | t+1,w => if w=[] then false else decide (w.take n=x) || contains n x t (w.drop n)

def valid (n : ℕ) : ℕ → List Bool → Bool
  | 0,w => decide (w=[])
  | t+1,w => if w=[] then true else
      decide (n ≤ w.length) && !contains n (w.take n) t (w.drop n) && valid n t (w.drop n)

def search (n : ℕ) : ℕ → Prog 42
  | 0 => putW 41 [false]
  | t+1 => .ifBlank 10 (putW 41 [false])
      (.prim (.clear 11) ⨾ mvL 11 10 n ⨾ .prim (.eq 11 9 12) ⨾ .ifBit 12 (putW 41 [true]) (search n t))

theorem search_run (n t : ℕ) (s : Store 42) :
    run (search n t) s 41 = [contains n (s 9) t (s 10)] ∧ run (search n t) s 0 = s 0 := by
  induction t generalizing s with
  | zero => simp [search,contains,run_putW]
  | succ t ih =>
    by_cases hz : s 10 = []
    · simp [search,contains,run_ifBlank,hz,run_putW]
    · simp only [search,run_ifBlank,if_neg hz,run_seq,run_prim,run_mvL (by decide : (11:Fin 42) ≠ 10),run_ifBit]
      by_cases he : (s 10).take n = s 9
      · simp [Prim.apply,Function.update_apply,he,contains,hz,run_putW]
      · simp [Prim.apply,Function.update_apply,he,contains,hz,ih]

def sizeTest (n : ℕ) : Prog 42 :=
  .prim (.copy 13 9) ⨾ .prim (.carry EtMR.zeroOp 13 13) ⨾ putW 14 (List.replicate n false) ⨾ .prim (.eq 13 14 15)

def verify (n : ℕ) : ℕ → Prog 42
  | 0 => .ifBlank 0 (putW 41 [true]) (putW 41 [false])
  | t+1 => .ifBlank 0 (putW 41 [true])
      (.prim (.clear 9) ⨾ mvL 9 0 n ⨾ sizeTest n ⨾ .ifBit 15
        (.prim (.copy 10 0) ⨾ search n t ⨾ .ifBit 41 (putW 41 [false]) (verify n t))
        (putW 41 [false]))

theorem verify_run (n t : ℕ) (s : Store 42) : run (verify n t) s 41 = [valid n t (s 0)] := by
  induction t generalizing s with
  | zero => by_cases hz : s 0=[] <;> simp [valid,verify,run_ifBlank,hz,run_putW]
  | succ t ih =>
    by_cases hz : s 0=[]
    · simp [verify,valid,run_ifBlank,hz,run_putW]
    · let a := run (sizeTest n) (run (mvL 9 0 n) (Function.update s 9 []))
      have facts : a 9=(s 0).take n ∧ a 0=(s 0).drop n ∧ a 15=[decide (n ≤ (s 0).length)] := by
        simp [a,sizeTest,run_seq,run_prim,Prim.apply,run_putW,EtMR.carryOp_zeroOp,run_mvL (by decide : (9:Fin 42) ≠ 0),Function.update_apply,List.replicate_inj]
      change run (.ifBlank 0 _ _) s 41 = _
      rw [run_ifBlank,if_neg hz,run_seq,run_prim,run_seq,run_seq]
      change run (.ifBit 15 _ _) a 41 = _
      have sr := search_run n t (Function.update a 10 (a 0))
      by_cases hs : n ≤ (s 0).length
      · simp only [run_ifBit,facts.2.2,hs,decide_true,List.head?,Option.getD_some,ite_true,run_seq,run_prim,Prim.apply]
        rw [sr.1]
        simp [Function.update_apply,facts.1,facts.2.1,valid,hz,hs,ih,sr.2,run_putW]
        split <;> simp_all
      · simp [run_ifBit,facts.2.2,hs,valid,hz,run_putW]

theorem contains_flat (n : ℕ) (hn : 0<n) (x : List Bool) (t : ℕ) (xs : List (List Bool))
    (hl : xs.length ≤ t) (hw : ∀ y∈xs, y.length=n) :
    contains n x t xs.flatten = decide (x ∈ xs) := by
  induction t generalizing xs with
  | zero => have : xs=[] := List.length_eq_zero_iff.mp (by omega);simp [this,contains]
  | succ t ih =>
    cases xs with
    | nil => simp [contains]
    | cons y ys =>
      have hy := hw y (.head ..)
      have ne : y ≠ [] := fun h => by simp [h] at hy;omega
      have hind :=  ih ys (by simpa using hl) (fun z hz => hw z (.tail _ hz))
      rw [contains,List.flatten_cons,if_neg (by simp [ne]),← hy,List.take_left,List.drop_left,hy,hind]
      simp [eq_comm]

theorem domain (n t : ℕ) (hn : 0<n) (w : List Bool) :
    valid n t w = true ↔ ∃ xs : List (List Bool), xs.flatten=w ∧ xs.length≤t ∧
      (∀ x∈xs, x.length=n) ∧ xs.Nodup := by
  induction t generalizing w with
  | zero =>
    constructor
    · intro h
      have e : w=[] := by simpa [valid] using h
      subst w
      exact ⟨[],by simp⟩
    · rintro ⟨xs,rfl,hl,_⟩
      have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
      simp [e,valid]
  | succ t ih =>
    by_cases hz : w=[]
    · subst w
      exact ⟨fun _ => ⟨[],by simp⟩,fun _ => by simp [valid]⟩
    rw [valid,if_neg hz]
    constructor
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] 
      rintro ⟨⟨hs,hm⟩,hrest⟩
      obtain ⟨xs,hx,hl,hw,hd⟩ := (ih _).mp hrest
      have hmem := contains_flat n hn (w.take n) t xs hl hw
      rw [hx,hm] at hmem
      refine ⟨w.take n :: xs,by simp [hx],by simpa using hl,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · simp [hs]
        · exact hw _ h
      · simp_all
    · rintro ⟨xs,rfl,hl,hw,hd⟩
      cases xs with
      | nil => simp at hz
      | cons x xs =>
        have hx := hw x (.head ..)
        have hr : xs.length ≤ t := by simpa using hl
        have ht : ∀ y∈xs,y.length=n := fun y hy => hw y (.tail _ hy)
        have hrec := (ih xs.flatten).mpr ⟨xs,rfl,hr,ht,hd.of_cons⟩
        have hm := contains_flat n hn x t xs hr ht
        have nmem := (List.nodup_cons.mp hd).1
        simp only [List.flatten_cons,←hx,List.take_left,List.drop_left,List.length_append,Nat.le_add_right,
          decide_true,Bool.true_and]
        rw [hx,hm,hrec]
        simp [nmem]
noncomputable def machine (n L T : ℕ) := pM (verify n L) T

theorem flags (n t : ℕ) : (verify n t).LoopFree ∧ (verify n t).CoinFree := by
  have lf (j : ℕ) : (search n j).LoopFree ∧ (search n j).CoinFree := by
    have c := cf_mvL (11:Fin 42) 10 n
    have u := coinFree_putW (41:Fin 42) [true]
    have v := coinFree_putW (41:Fin 42) [false]
    simp only [CoinFree] at *
    induction j with
    | zero => exact ⟨loopFree_putW ..,coinFree_putW ..⟩
    | succ j ih => simp [search,LoopFree,coinFreeB,lf_mvL,loopFree_putW,u,v,c,ih.1,ih.2]
  have h := cf_mvL (9:Fin 42) 0 n
  have p := coinFree_putW (14:Fin 42) (List.replicate n false)
  have q := coinFree_putW (41:Fin 42) [true]
  have r := coinFree_putW (41:Fin 42) [false]
  simp only [CoinFree] at *
  induction t with
  | zero => simp [verify,LoopFree,coinFreeB,loopFree_putW,q,r]
  | succ t ih => simp [verify,sizeTest,LoopFree,coinFreeB,lf_mvL,loopFree_putW,(lf t).1,(lf t).2,h,p,q,r,ih.1,ih.2]

def budget (n L T : ℕ) := KM*(T+(L+1)^2*(10*n+60)+1)^2

theorem cost (n L T : ℕ) : (machine n L T).cost ≤ budget n L T := by
  have hs (t : ℕ) : pcount (search n t) ≤ (t+1)*(2*n+15) := by
    induction t with
    | zero => simp [search,pcount_putW]
    | succ t ih =>
      simp [search,pcount,pcount_putW,pcount_mvL] 
      nlinarith
  have hv (t : ℕ) : pcount (verify n t) ≤ (t+1)^2*(10*n+60) := by
    induction t with
    | zero => simp [verify,pcount,pcount_putW]
    | succ t ih =>
      simp only [verify,sizeTest,pcount,pcount_putW,pcount_mvL,List.length_replicate,List.length_cons,List.length_nil]
      have := hs t
      nlinarith
  apply (cost_pM_le _ (flags ..).1 _).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hv L;omega) _)

theorem law (n L T : ℕ) (w : List Bool) (hw : w.length≤T) :
    (machine n L T).run w = PMF.pure [valid n L w] := by
  rw [machine,run_pM _ (flags ..).1 (flags ..).2 _ _ hw,verify_run]
  rfl

end Foundations.DistinctECBAdmission

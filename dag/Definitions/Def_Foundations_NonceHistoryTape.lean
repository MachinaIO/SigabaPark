import Definitions.Def_Foundations_NonceCounterWire

/-! Search an ordered, framed nonce history in an adaptive challenger. The
number of inspected records is bounded by its public query budget. -/
namespace Foundations.NonceHistoryTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP GGMHM ElGamalM

def scan (B : ℕ) : ℕ → Prog 42
  | 0 => putW 41 [false]
  | T+1 => .ifBlank 10 (putW 41 [false])
      (.prim (.clear 11) ⨾ rdN 11 10 39 B ⨾ .prim (.eq 11 9 12) ⨾
        .ifBit 12 (putW 41 [true]) (scan B T))

theorem flags (B T : ℕ) : (scan B T).LoopFree ∧ (scan B T).CoinFree := by
  have a := coinFree_putW (41:Fin 42) [false]
  have b := coinFree_putW (41:Fin 42) [true]
  have c := cf_rdN (11:Fin 42) 10 39 B
  simp only [CoinFree] at *
  induction T with
  | zero => exact ⟨loopFree_putW ..,a⟩
  | succ T ih => simp [scan,LoopFree,coinFreeB,loopFree_putW,lf_rdN,a,b,c,ih.1,ih.2]

theorem scan_run (B T : ℕ) (x : List Bool) (xs : List (List Bool)) (s : Store 42)
    (hx : s 9=x) (hs : s 10=encodeTuple xs) (hd : s 39=[])
    (hl : xs.length ≤ T) (hw : ∀ y∈xs, y.length<B) :
    run (scan B T) s 41 = [decide (x ∈ xs)] := by
  induction T generalizing s xs with
  | zero =>
    have : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this,scan,run_putW]
  | succ T ih =>
    cases xs with
    | nil => simp [scan,run_ifBlank,hs,encodeTuple_nil,run_putW]
    | cons a xs =>
      have ha : s 10 ≠ [] := by
        rw [hs,encodeTuple_cons]
        simp [MultiTapeTM.frame]
      rw [scan,run_ifBlank,if_neg ha,run_seq,run_prim,run_seq,
        run_rdN (by decide) (by decide) (by decide) a (encodeTuple xs) B _
          (by simpa [Prim.apply,Function.update_apply] using hs.trans (encodeTuple_cons ..))
          (by simpa [Prim.apply,Function.update_apply] using hd) (hw _ (.head ..)),run_seq,run_prim,run_ifBit]
      by_cases he : a=x
      · simp [Prim.apply,Function.update_apply,hx,he,run_putW]
      · simp [Prim.apply,Function.update_apply,hx,he,Ne.symm he]
        apply ih xs
        · simp [hx]
        · simp
        · simp [hd]
        · simpa using hl
        · exact fun y hy => hw y (.tail _ hy)

def cap (v T : ℕ) := 8*(v+1)*(T+1)+8
noncomputable def machine (v T : ℕ) :=
  parseM [9,10] (scan (v+1) T) (cap v T) (cap v T)

theorem law (v T : ℕ) (x : List Bool) (xs : List (List Bool))
    (hx : x.length=v) (hl : xs.length≤T) (hw : ∀ y∈xs, y.length=v) :
    (machine v T).run (encodeTuple [x,encodeTuple xs]) = PMF.pure [decide (x ∈ xs)] := by
  have len := Glue.length_encodeTuple_eq xs v hw
  have hb : xs.length*(2*v+1) ≤ T*(2*v+1) := Nat.mul_le_mul_right _ hl
  have hi : (encodeTuple [x,encodeTuple xs]).length < cap v T := by
    rw [PRFMAC.length_two,hx,len];unfold cap;nlinarith
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by simp;rw [PRFMAC.length_two] at hi;omega) hi.le,scan_run _ _ x xs _ rfl rfl rfl hl
      (fun y hy => by rw [hw y hy];omega)]

def budget (v T : ℕ) := KM*(20*cap v T+T*(10*v+35)+20)^2

theorem cost (v T : ℕ) : (machine v T).cost ≤ budget v T := by
  have h (t : ℕ) : pcount (scan (v+1) t) ≤ t*(10*v+35)+2 := by
    induction t with
    | zero => simp [scan,pcount_putW]
    | succ t ih =>
      simp only [scan,pcount,pcount_putW,pcount_rdN,List.length_cons,List.length_nil]
      simp only [Nat.add_mul,Nat.one_mul]
      omega
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [List.length_cons,List.length_nil]
  have := h T
  omega

end Foundations.NonceHistoryTape

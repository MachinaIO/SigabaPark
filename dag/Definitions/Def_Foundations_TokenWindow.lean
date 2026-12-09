import Definitions.Def_Foundations_ClockOTP
import Definitions.Def_Foundations_GlueP_Bounded
/-! Boneh–Shoup §18.5.1, p. 736. The input consists of the proposed token and two padded lists: the live cached tokens and outputs at the valid slots. All padding is explicitly tagged. The cost below includes the entire decision scan. Producing and maintaining the lists is external to this machine. -/
namespace Foundations.TokenWindow
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev Word := List Bool
def cell (w : ℕ) : Option Word → Word
  | none => false :: List.replicate w false
  | some v => true :: v
def cells (w : ℕ) (xs : List (Option Word)) := xs.flatMap (cell w)
def fits (w : ℕ) (xs : List (Option Word)) := ∀ v, some v∈xs → v.length=w
def scan (w : ℕ) (hit : Bool) (otherwise : Prog 42) : ℕ → Prog 42
  | 0 => otherwise
  | n+1 => putW 2 [] ⨾ mvL 2 0 (w+1) ⨾ .prim (.eq 1 2 3) ⨾
      .ifBit 3 (putW 41 [hit]) (scan w hit otherwise n)
def program (w r d : ℕ) : Prog 42 :=
  putW 1 [true] ⨾ mvL 1 0 w ⨾ scan w false (scan w true (putW 41 [false]) d) r
def cap (w r d : ℕ) := w+(r+d)*(w+1)
noncomputable def machine (w r d : ℕ) := boundedM (program w r d) (cap w r d)

theorem scan_shape (w : ℕ) (b : Bool) (P : Prog 42) (l : P.LoopFree) (c : P.CoinFree) (n : ℕ) :
    (scan w b P n).LoopFree ∧ (scan w b P n).CoinFree := by
  induction n with
  | zero => exact ⟨l,c⟩
  | succ n ih =>
    refine ⟨⟨loopFree_putW ..,lf_mvL ..,trivial,loopFree_putW ..,ih.1⟩,?_⟩
    have a := cf_mvL (2:Fin 42) 0 (w+1)
    have k := coinFree_putW (41:Fin 42) [b]
    have e := ih.2
    simp only [CoinFree] at *
    simp [scan,coinFreeB,a,k,e,putW]
theorem shape (w r d : ℕ) : (program w r d).LoopFree ∧ (program w r d).CoinFree := by
  have j := scan_shape w true _ (loopFree_putW (41:Fin 42) [false]) (coinFree_putW ..) d
  have h := scan_shape w false _ j.1 j.2 r
  exact ⟨⟨loopFree_putW ..,lf_mvL ..,h.1⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) h.2)⟩

theorem cells_len (w : ℕ) (xs : List (Option Word)) (ok : fits w xs) :
    (cells w xs).length = xs.length*(w+1) := by
  induction xs with
  | nil => simp [cells]
  | cons x xs ih =>
    have tail : fits w xs := fun v h => ok v (List.mem_cons_of_mem _ h)
    change (cell w x ++ cells w xs).length = _
    have hx : (cell w x).length=w+1 := by cases x with
      | none => simp [cell]
      | some v => simp [cell,ok v (.head _)]
    rw [List.length_append,hx,ih tail,List.length_cons,Nat.succ_mul];omega

theorem scan_run (w : ℕ) (hit : Bool) (P : Prog 42) (xs : List (Option Word)) (ok : fits w xs)
    (tail v result : Word) (endLaw : ∀ s : Store 42, s 0=tail → s 1=true::v → run P s 41=result)
    (s : Store 42) (h0 : s 0=cells w xs ++ tail) (h1 : s 1=true::v) :
    run (scan w hit P xs.length) s 41 = if some v ∈ xs then [hit] else result := by
  induction xs generalizing s with
  | nil => simpa [scan] using endLaw s (by simpa [cells] using h0) h1
  | cons x xs ih =>
    let c := cell w x
    let rest := cells w xs ++ tail
    have cL : c.length=w+1 := by cases x with
      | none => simp [c,cell]
      | some z => simp [c,cell,ok z (.head _)]
    have h0' : s 0=c++rest := by simpa [c,rest,cells,List.append_assoc] using h0
    have e : (true::v)=c ↔ x=some v := by cases x <;> simp [c,cell,eq_comm]
    let u : Store 42 := Function.update (Function.update (Function.update s 2 c) 0 rest) 3 [decide ((true::v)=c)]
    have start : run (.prim (.eq 1 2 3)) (run (mvL 2 0 (w+1)) (run (putW 2 []) s)) = u := by
      clear h0
      rw [run_mvL (show (2:Fin 42)≠0 by decide),run_putW]
      funext j;by_cases a : j=0 <;> by_cases b : j=1 <;> by_cases d : j=2 <;> by_cases f : j=3 <;>
        simp_all [u,run_prim,Prim.apply,←cL,Function.update_apply]
    rw [List.length_cons,scan,run_seq,run_seq,run_seq,start,run_ifBit]
    by_cases h : x=some v
    · simp [u,e,h,hd,run_putW]
    · have next := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv)) u (by simp [u,rest]) (by simp [u,h1])
      simp [u,e,h,hd] at next ⊢
      simpa [Ne.symm h] using next

theorem run_machine (w : ℕ) (v : Word) (r d : List (Option Word)) (hv : v.length=w)
    (hr : fits w r) (hd : fits w d) :
    (machine w r.length d.length).run (v ++ cells w r ++ cells w d) =
      PMF.pure [decide (some v ∉ r ∧ some v ∈ d)] := by
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by
    simp [cap,hv,cells_len _ _ hr,cells_len _ _ hd,Nat.add_mul])]
  rw [program,run_seq,run_seq,run_putW,run_mvL (show (1:Fin 42)≠0 by decide)]
  have last (s : Store 42) (h0 : s 0=cells w d) (h1 : s 1=true::v) :
      run (scan w true (putW 41 [false]) d.length) s 41 = if some v∈d then [true] else [false] := by
    exact scan_run w true _ d hd [] v [false] (by simp [run_putW]) s (by simpa using h0) h1
  rw [scan_run _ _ _ r hr (cells w d) v _ last]
  · by_cases a : some v∈r <;> by_cases b : some v∈d <;> simp [a,b]
  all_goals simp [inputStore,←hv,List.append_assoc]

theorem scan_count (w n : ℕ) (b : Bool) (P : Prog 42) :
    (scan w b P n).pcount ≤ P.pcount+n*(2*w+12) := by
  induction n with
  | zero => simp [scan]
  | succ n ih => simp [scan,pcount,pcount_putW,pcount_mvL];nlinarith
def bound (w r d : ℕ) := (GGMHM.KM+6*3^42*65*241)*(cap w r d+2*w+10+(r+d)*(2*w+12))^2
theorem cost (w r d : ℕ) : (machine w r d).cost ≤ bound w r d := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have a := scan_count w r false (scan w true (putW 41 [false]) d)
  have b := scan_count w d true (putW 41 [false])
  simp [pcount_putW] at b
  simp [program,pcount,pcount_putW,pcount_mvL];nlinarith

def padded (n : ℕ) (xs : List Word) : List (Option Word) :=
  xs.map some ++ List.replicate (n-xs.length) none
theorem padded_len (n : ℕ) (xs : List Word) (h : xs.length≤n) : (padded n xs).length=n := by
  simp [padded];omega
theorem padded_has (n : ℕ) (xs : List Word) (v : Word) :
    some v ∈ padded n xs ↔ v ∈ xs := by simp [padded]
theorem padded_fits (w n : ℕ) (xs : List Word) (h : ∀ z∈xs, z.length=w) :
    fits w (padded n xs) := fun v hv => h v ((padded_has ..).mp hv)

def kept (t c : ℕ) (h : ClockOTP.History Word) :=
  (ClockOTP.prune (ClockOTP.slot t) c h).map Prod.snd
noncomputable def expected (F : ℕ → Word) (t c : ℕ) :=
  (ClockOTP.window (ClockOTP.slot t) c).toList.map F

theorem decision (F : ℕ → Word) (t c : ℕ) (h : ClockOTP.History Word) (v : Word) :
    (ClockOTP.check F t c h v).1 =
      decide (v ∉ kept t c h ∧ v ∈ expected F t c) := by
  have fresh : ClockOTP.fresh (ClockOTP.slot t) c h v=true ↔ v ∉ kept t c h := by
    simp [ClockOTP.fresh,kept,List.any_eq_false,List.mem_map]
    grind
  have hit : v ∈ expected F t c ↔ ∃ j ∈ ClockOTP.window (ClockOTP.slot t) c, F j=v := by
    simp [expected,List.mem_map]
  simp only [ClockOTP.check,← hit,Bool.and_eq_true,decide_eq_true_eq,fresh]
  split <;> rename_i hcase <;> simp_all

theorem checked_window (F : ℕ → Word) (w t c r : ℕ) (h : ClockOTP.History Word) (v : Word)
    (hv : v.length=w) (hr : (kept t c h).length ≤ r)
    (hl : ∀ z∈kept t c h,z.length=w) (hf : ∀ j, (F j).length=w) :
    let old := padded r (kept t c h)
    let targets := padded (2*c+1) (expected F t c)
    (machine w r (2*c+1)).run (v ++ cells w old ++ cells w targets) =
      PMF.pure [(ClockOTP.check F t c h v).1] := by
  dsimp only
  have n : (expected F t c).length ≤ 2*c+1 := by simpa [expected] using ClockOTP.window_card (ClockOTP.slot t) c
  have hfit : ∀ z ∈ expected F t c, z.length=w := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact hf j
  simpa only [padded_len _ _ hr,padded_len _ _ n,padded_has,decision] using
    run_machine w v (padded r (kept t c h)) (padded (2*c+1) (expected F t c)) hv
      (padded_fits w r _ hl) (padded_fits w (2*c+1) _ hfit)

end Foundations.TokenWindow

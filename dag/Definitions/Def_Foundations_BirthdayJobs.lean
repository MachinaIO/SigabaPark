import Definitions.Def_Foundations_BirthdayPacked
import Definitions.Def_Foundations_GlueP_Bounded

namespace Foundations.BirthdayJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP BirthdayRecordTape Cslib
open MultiTapeTM Probability.PMF

def job (x m : W) := frame (x ++ frame m) ++ m
def argWidth (B n : ℕ) := B+2*n+1
def jobWidth (B n : ℕ) := 2*argWidth B n+1+n

def emit (B n : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ .prim (.copy 3 4) ⨾ frmN 1 3 n ⨾ .prim (.clear 2) ⨾
  frmN 2 1 (argWidth B n) ⨾ mvL 2 4 n ⨾ frmN 41 2 (jobWidth B n)

theorem emit_run (B n : ℕ) (s : Store 42) (hx : (s 0).length ≤ B) (hm : (s 4).length = n) :
    (emit B n).run s 0 = s 0 ∧ (emit B n).run s 6 = s 6 ∧
    (emit B n).run s 41 = s 41 ++ frame (job (s 0) (s 4)) := by
  simp only [emit,run_seq,run_prim]
  rw [run_frmN (o := (1:Fin 42)) (a := 3) (by decide) _ _ (by simp [Prim.apply,hm]),
    run_frmN (o := (2:Fin 42)) (a := 1) (by decide) _ _ (by simp [Prim.apply,argWidth,hm] <;> omega),
    run_mvL (by decide),
    run_frmN (o := (41:Fin 42)) (a := 2) (by decide) _ _ (by simp [Prim.apply,jobWidth,argWidth,hm] <;> omega)]
  simp [Prim.apply,job,← hm]

theorem emit_shape (B n : ℕ) : (emit B n).LoopFree ∧ (emit B n).CoinFree := by
  refine ⟨⟨trivial,trivial,lf_frmN ..,trivial,lf_frmN ..,lf_mvL ..,lf_frmN ..⟩,?_⟩
  simp only [emit,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,trivial,cf_frmN ..,trivial,cf_frmN ..,cf_mvL ..,cf_frmN ..⟩

def code (B n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | k+1 => .prim (.clear 4) ⨾ coinsL 4 6 n ⨾ emit B n ⨾ code B n k

theorem lf (B n : ℕ) : ∀ k, (code B n k).LoopFree
  | 0 => trivial
  | k+1 => ⟨trivial,lf_coinsL ..,(emit_shape ..).1,lf B n k⟩

def jobs {k n : ℕ} (x : W) (v : Fin k → Fin n → Bool) :=
  List.ofFn fun i => job x (List.ofFn (v i))

theorem law_code (B n k : ℕ) (s : Store 42) (hx : (s 0).length ≤ B) (hc : s 6 = []) :
    ((code B n k).law s).map (fun z => z 41) =
      (iid (uniformOfFintype (Fin n → Bool)) k).map (fun v => s 41 ++ encodeTuple (jobs (s 0) v)) := by
  induction k generalizing s with
  | zero => simp [code,law_eq_run_of_coinFree _ (rfl : (Prog.nop (41:Fin 42)).CoinFree),
      run_nop,iid,jobs,encodeTuple_nil]
  | succ k ih =>
    rw [code,law_seq,law_prim,PMF.pure_bind,law_seq,law_coinsL (by decide) _ _ (by simpa [Prim.apply] using hc)]
    simp only [BitString.uniformList,PMF.map_comp,PMF.bind_map,Function.comp_apply,
      PMF.map_bind,iid]
    change _ = PMF.map _ ((uniformOfFintype (Fin n → Bool)).bind _)
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [law_seq,law_eq_run_of_coinFree _ (emit_shape ..).2,PMF.pure_bind]
    let z := Function.update (Prim.apply (.clear (4:Fin 42)) s) 4 (List.ofFn a)
    have hz : z 4 = List.ofFn a := by simp [z]
    have hx' : z 0 = s 0 := by simp [z,Prim.apply]
    have hc' : z 6 = s 6 := by simp [z,Prim.apply]
    have ha' : z 41 = s 41 := by simp [z,Prim.apply]
    have he := emit_run B n z (hx' ▸ hx) (by simp [hz])
    change ((code B n k).law ((emit B n).run z)).map _ = _
    rw [ih _ (by simpa only [he.1,hx'] using hx) (by rw [he.2.1,hc',hc]),PMF.map_comp]
    congr 1
    funext v
    have hj : jobs (s 0) (Fin.cons a v) = job (s 0) (List.ofFn a) :: jobs (s 0) v := by
      simp [jobs,List.ofFn_succ]
    simp only [Function.comp_apply,hj,encodeTuple_cons,he.1,he.2.2,hx',ha',hz,List.append_assoc]

noncomputable def machine (B n k : ℕ) := boundedM (code B n k) B

theorem law (B n k : ℕ) (x : W) (hx : x.length ≤ B) :
    (machine B n k).run x =
    (iid (uniformOfFintype (Fin n → Bool)) k).map (fun v => encodeTuple (jobs x v)) := by
  rw [machine,boundedM,XProg.run_toMachineB (.prog (code B n k)) (wf_of_lf _ (lf ..)),XProg.law_prog,
    List.take_of_length_le (by omega)]
  simpa [inputStore] using law_code B n k (inputStore 0 x) (by simpa [inputStore] using hx) (by simp [inputStore])

end Foundations.BirthdayJobs

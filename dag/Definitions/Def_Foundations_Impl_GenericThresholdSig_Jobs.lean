import Definitions.Def_Foundations_Impl_GenericThresholdSig_JobRow

/-! # Routing the ordinary signature checks from the threshold combiner's input -/
namespace Foundations.GenericThresholdSig.JobTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP EtMR

def rows (B n : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 8
  | t+1 => row B n ⨾ rows B n t

theorem rows_shape (B n t : ℕ) : (rows B n t).LoopFree ∧ (rows B n t).CoinFree := by
  induction t with
  | zero => exact ⟨trivial,rfl⟩
  | succ t ih => exact ⟨⟨(row_shape ..).1,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq (row_shape ..).2 ih.2⟩

theorem rows_count (B n t : ℕ) : pcount (rows B n t) ≤ t*(1000*(n+1)*(B+1))+1 := by
  induction t with
  | zero => simp [rows,Prog.nop,pcount]
  | succ t ih =>
    simp only [rows,pcount]
    rw [Nat.succ_mul t]
    have h := row_count B n
    omega

theorem rows_run (b : Signature.Params) (B n : ℕ) (keys : List Word) (m acc : Word)
    (js : List ℕ) (ws : List Word) (hl : js.length = ws.length)
    (hn : keys.length = n) (hb : n ≤ B) (hk : ∀ k ∈ keys, k.length ≤ B) (hm : m.length ≤ B)
    (hp : (Signature.paramsWord b).length ≤ B) (hj : ∀ j ∈ js, 1 ≤ j ∧ j ≤ n) (hw : ∀ w ∈ ws, w.length ≤ B) :
    run (rows B n js.length) (env (encodeTuple keys) m (encodeTuple (js.map unary)) (encodeTuple ws) acc (Signature.paramsWord b)) =
      env (encodeTuple keys) m [] [] (acc ++ encodeTuple (BlameTape.jobs b n (encodeTuple keys) m (js.zip ws))) (Signature.paramsWord b) := by
  induction js generalizing ws acc with
  | nil => cases ws <;> simp_all [rows,run_nop,BlameTape.jobs,encodeTuple_nil]
  | cons v vs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨hv,hu⟩ := hj v (by simp)
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
      let j : Fin keys.length := ⟨v,by omega⟩
      have he : Threshold.share n (encodeTuple keys) (v+1) = keys[j] := by
        simp only [Threshold.share,← hn,decodeTuple_encodeTuple,Nat.add_sub_cancel,List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : v < keys.length), Option.getD_some]
        rfl
      simp only [List.length_cons,List.map_cons,encodeTuple_cons,rows,run_seq]
      rw [row_run b B n keys j _ _ _ _ _ hn hb hk hm (hw _ (by simp)) hp]
      rw [ih _ _ (by simpa using hl) (fun v hv => hj v (by simp [hv])) (fun w hw' => hw w (by simp [hw']))]
      simp [BlameTape.jobs,encodeTuple_cons,he,List.append_assoc,j]

def ins : List (Fin 42) := [1,4,5,6,7]
def prepP (b : Signature.Params) (B n t : ℕ) : Prog 42 :=
  putW 9 (Signature.paramsWord b) ⨾ keepP regs ⨾ rows B n t ⨾ .prim (.copy 41 8)
noncomputable def prepM (b : Signature.Params) (B n t : ℕ) :=
  parseM ins (prepP b B n t) (B+1) B

theorem prep_shape (b : Signature.Params) (B n t : ℕ) :
    (prepP b B n t).LoopFree ∧ (prepP b B n t).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_keepP ..,(rows_shape ..).1,trivial⟩,
   SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_keepP ..)
    (SchnorrM.SchnorrImpl.cf_seq (rows_shape ..).2 rfl))⟩

theorem prep_run (p : ThresholdSig.Params) (b : Signature.Params) (B : ℕ) (keys : List Word)
    (m : Word) (J : Finset ℕ) (ws : List Word) (hn : keys.length = p.n) (hj : Threshold.IsIndexSet p.n p.t J)
    (hws : ws.length = p.t) (hb : p.n ≤ B) (hp : (Signature.paramsWord b).length ≤ B)
    (hB : (encodeTuple [ThresholdSig.paramsWord p,encodeTuple keys,m,encFinset J,encodeTuple ws]).length ≤ B) :
    (prepM b B p.n p.t).run (encodeTuple [ThresholdSig.paramsWord p,encodeTuple keys,m,encFinset J,encodeTuple ws]) =
      PMF.pure (encodeTuple (BlameTape.jobs b p.n (encodeTuple keys) m ((J.sort (· ≤ ·)).zip ws))) := by
  let xs := [ThresholdSig.paramsWord p,encodeTuple keys,m,encFinset J,encodeTuple ws]
  have memberLen (xs : List Word) (w : Word) (h : w ∈ xs) : w.length ≤ (encodeTuple xs).length := by
    rw [GGM.length_encodeTuple']
    exact (by omega : w.length ≤ 2*w.length+1) |>.trans (List.le_sum_of_mem (List.mem_map_of_mem (f:=fun x : Word => 2*x.length+1) h))
  have hlen (w : Word) (hw : w ∈ xs) : w.length ≤ B := (memberLen _ _ hw).trans hB
  have hk := hlen _ (by simp [xs] : encodeTuple keys ∈ xs)
  have hs := hlen _ (by simp [xs] : encodeTuple ws ∈ xs)
  have hm := hlen _ (by simp [xs] : m ∈ xs)
  rw [prepM,run_parseM ins (by unfold ins Reserved; decide) _ (prep_shape ..).1 (prep_shape ..).2 _ _ xs rfl
    (fun w hw => Nat.lt_succ_of_le (hlen w hw)) hB]
  rw [prepP,run_seq,run_putW,run_seq]
  have he : run (keepP regs) (Function.update (ld ins xs) 9 (Signature.paramsWord b)) =
      env (encodeTuple keys) m (encFinset J) (encodeTuple ws) [] (Signature.paramsWord b) := by
    apply HashSignS.keep_eq
    · intro t ht; simp [regs] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [env,regs,ins,ld,updApp,xs]
    · intro t ht; simp [regs] at ht; simp [env,regs,ld,updApp,Function.update_apply,ht]
  rw [he,run_seq]
  have hl : (J.sort (· ≤ ·)).length = p.t := by simpa using hj.2
  rw [← hl]
  rw [show encFinset J = encodeTuple ((J.sort (· ≤ ·)).map unary) from rfl,
    rows_run _ _ _ _ _ _ _ _ (hl.trans hws.symm) hn hb
      (fun w hw => (memberLen _ _ hw).trans hk) hm hp (fun v hv => by
        have hv' := hj.1 (show v ∈ J by simpa using hv)
        exact Finset.mem_Icc.mp hv') (fun w hw => (memberLen _ _ hw).trans hs)]
  simp [run_prim,Prim.apply,env,regs,ld,updApp]

end Foundations.GenericThresholdSig.JobTape

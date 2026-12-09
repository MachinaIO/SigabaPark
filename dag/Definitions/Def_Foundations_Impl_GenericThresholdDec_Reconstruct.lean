import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires

/-! # Generic threshold reconstruction by the ordinary sharing combiner

Strip the success bit from each participating server's output, preserve the
sorted index set, call the base reconstruction machine, decode its output
according to the primitive convention and add the threshold success bit.
-/
namespace Foundations.GenericThresholdDec.Reconstruct
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)

def rows (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 7
  | n+1 => rdN 8 7 39 (B+2) ⨾ .prim (.tail 8) ⨾ frmN 9 8 B ⨾ rows B n

theorem row_shape (B n : ℕ) : (rows B n).LoopFree ∧ (rows B n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => exact ⟨⟨lf_rdN ..,trivial,lf_frmN ..,ih.1⟩,
      SchnorrM.SchnorrImpl.cf_seq (cf_rdN ..) (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_frmN ..) ih.2))⟩

theorem row_count (B n : ℕ) : pcount (rows B n) ≤ n*(30*(B+1))+1 := by
  induction n with
  | zero => simp [rows,Prog.nop,pcount]
  | succ n ih =>
    simp only [rows,pcount,pcount_rdN,pcount_frmN]; rw [Nat.succ_mul n]; omega

def state (s : Store 42) (src acc : Word) := Function.update (Function.update s 7 src) 9 acc

theorem rows_run (B : ℕ) (xs : List Word) (s : Store 42) (acc : Word) (h8 : s 8 = []) (h39 : s 39 = [])
    (h : ∀ x ∈ xs, x.length ≤ B) :
    run (rows B xs.length) (state s (encodeTuple (xs.map (true :: ·))) acc) =
      state s [] (acc ++ encodeTuple xs) := by
  induction xs generalizing acc with
  | nil => simp [rows,run_nop,encodeTuple_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [List.length_cons,List.map_cons,encodeTuple_cons,rows,run_seq]
    rw [run_rdN (by decide) (by decide) (by decide) (true::x) (encodeTuple (xs.map (true :: ·))) _ _
      (by simp [state]) (by simp [state,h39]) (by simp; omega),run_prim,run_frmN (by decide) _ _
      (by simpa [Prim.apply,state,h8] using hx)]
    have e : Function.update (Function.update (Function.update
          (Function.update (Function.update (state s (frame (true::x) ++ encodeTuple (xs.map (true :: ·))) acc)
          8 ((state s (frame (true::x) ++ encodeTuple (xs.map (true :: ·))) acc) 8 ++ true::x)) 7
          (encodeTuple (xs.map (true :: ·)))) 8 x) 9 (acc ++ frame x)) 8 [] =
        state s (encodeTuple (xs.map (true :: ·))) (acc ++ frame x) := by
      funext j; by_cases j=7 <;> by_cases j=8 <;> by_cases j=9 <;> simp_all [state,Function.update_apply]
    simp only [Prim.apply,Function.update_self,Function.update_of_ne (by decide : (8:Fin 42) ≠ 7)]
    simp [state,h8] at e ⊢
    rw [e]
    simpa [state,List.append_assoc,encodeTuple_cons] using ih (acc ++ frame x) (fun z hz => h z (by simp [hz]))

def ins : List (Fin 42) := [1,2,3,4,6,7]
def prepP (p : ThresholdDec.Params) (B : ℕ) : Prog 42 :=
  rows B p.t ⨾ putW 10 (SecretSharing.paramsWord words (sp p)) ⨾ frmL 41 B [10,6,9]
noncomputable def prep (p : ThresholdDec.Params) (B : ℕ) := parseM ins (prepP p B) (B+1) B
theorem prep_shape (p : ThresholdDec.Params) (B : ℕ) : (prepP p B).LoopFree ∧ (prepP p B).CoinFree :=
  ⟨⟨(row_shape ..).1,loopFree_putW ..,lf_frmL ..⟩,
   SchnorrM.SchnorrImpl.cf_seq (row_shape ..).2 (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..))⟩

theorem prep_run (p : ThresholdDec.Params) (B : ℕ) (pk c d : Word) (J : Finset ℕ) (xs : List Word)
    (hl : xs.length = p.t) (hp : (SecretSharing.paramsWord words (sp p)).length ≤ B)
    (hx : (encodeTuple [ThresholdDec.paramsWord p,pk,c,d,encFinset J,encodeTuple (xs.map (true :: ·))]).length ≤ B) :
    (prep p B).run (encodeTuple [ThresholdDec.paramsWord p,pk,c,d,encFinset J,encodeTuple (xs.map (true :: ·))]) =
      PMF.pure (encodeTuple [SecretSharing.paramsWord words (sp p),encFinset J,encodeTuple xs]) := by
  have h (vs : List Word) (v : Word) (hv : v ∈ vs) : v.length ≤ (encodeTuple vs).length := by
    rw [GGM.length_encodeTuple']
    exact (by omega : v.length ≤ 2*v.length+1) |>.trans (List.le_sum_of_mem (List.mem_map_of_mem (f:=fun z : Word => 2*z.length+1) hv))
  let vs := [ThresholdDec.paramsWord p,pk,c,d,encFinset J,encodeTuple (xs.map (true :: ·))]
  have hb (v : Word) (hv : v ∈ vs) := (h _ v hv).trans hx
  have hs := hb _ (by simp [vs] : encodeTuple (xs.map (true :: ·)) ∈ vs)
  have hj := hb _ (by simp [vs] : encFinset J ∈ vs)
  have he : (encodeTuple xs).length ≤ (encodeTuple (xs.map (true :: ·))).length := by
    clear hl hs hj hb hx vs; induction xs with
    | nil => simp
    | cons x xs ih => simp [encodeTuple_cons]; omega
  rw [prep,run_parseM ins (by unfold ins Reserved; decide) _ (prep_shape ..).1 (prep_shape ..).2 _ _ vs rfl
    (fun v hv => Nat.lt_succ_of_le (hb v hv)) hx,prepP,run_seq]
  let s := ld ins vs
  have e : s = state s (encodeTuple (xs.map (true :: ·))) [] := by
    funext j; by_cases j=7 <;> by_cases j=9 <;> simp_all [state,s,ld,updApp,vs,ins,Function.update_apply]
  rw [show run (rows B p.t) s = state s [] ([] ++ encodeTuple xs) from by
    conv_lhs => rw [← hl,e]
    apply rows_run _ _ _ _ (by simp [s,vs,ld,updApp,ins]) (by simp [s,vs,ld,updApp,ins])
    intro z hz
    have ht := h _ (true::z) (List.mem_map_of_mem (f:=(true :: ·)) hz)
    simp at ht; omega]
  rw [run_seq,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro j hj'; simp at hj'; rcases hj' with rfl|rfl|rfl <;> simp [state,s,vs,ins,ld,updApp,hp,hj] <;> omega)]
  simp [state,s,vs,ins,ld,updApp]

noncomputable def machine (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (B : ℕ) :=
  let C := Wires.decoded (S.machine SecretSharing.Alg.combine)
  (prep p B).andThenLin (C.andThenLin (Wires.emitM true C.time))

theorem machine_run (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (B : ℕ) (pk c d : Word) (J : Finset ℕ) (xs : List Word)
    (hl : xs.length = p.t) (hp : (SecretSharing.paramsWord words (sp p)).length ≤ B)
    (hx : (encodeTuple [ThresholdDec.paramsWord p,pk,c,d,encFinset J,encodeTuple (xs.map (true :: ·))]).length ≤ B) :
    (machine p S B).run (encodeTuple [ThresholdDec.paramsWord p,pk,c,d,encFinset J,encodeTuple (xs.map (true :: ·))]) =
      (SecretSharing.combine (Z:=words) (sp p) S J xs).map (fun w => encodeTuple [true::w]) := by
  let C := Wires.decoded (S.machine SecretSharing.Alg.combine)
  let y := encodeTuple [SecretSharing.paramsWord words (sp p),encFinset J,encodeTuple xs]
  have hc : C.run y = SecretSharing.combine (Z:=words) (sp p) S J xs := by
    rw [show C.run y = _ from Wires.decoded_run _ _]
    unfold SecretSharing.combine out1 Impl.run
    rw [PMF.map_comp]; rfl
  rw [machine,Machine.run_andThenLin,prep_run _ _ _ _ _ _ _ hl hp hx,PMF.pure_bind,Machine.run_andThenLin,← hc,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  exact Wires.emit_run true C.time w (MLoop.length_le_time_of_mem_run C y w hw)

end Foundations.GenericThresholdDec.Reconstruct

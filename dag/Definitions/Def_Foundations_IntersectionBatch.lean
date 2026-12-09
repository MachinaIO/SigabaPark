import Definitions.Def_Foundations_IntersectionComputational
import Definitions.Def_Foundations_RevocationTreeBatch

/-! # Preparing the OPRF simulator's batch from fixed-schedule oracle answers
Each of Alice's identifiers is public to her. Read the corresponding tag,
write the framed identifier–tag pair, and keep the entire tag vector as the
last frame for the tag-view encoder.
-/
namespace Foundations.IntersectionBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open SessionSplice IntersectionSessions IntersectionOracle

def calls (N m : ℕ) : List Wd → Prog 42
  | [] => frmL 41 N [9]
  | x::xs => putW 3 x ⨾ mvL 4 2 m ⨾ frmL 5 N [3,4] ⨾ frmL 41 N [5] ⨾ calls N m xs

theorem flags (N m : ℕ) (xs : List Wd) : (calls N m xs).LoopFree ∧ (calls N m xs).CoinFree := by
  induction xs with
  | nil => exact ⟨lf_frmL ..,cf_frmL ..⟩
  | cons x xs ih =>
    obtain ⟨hl,hc⟩ := ih
    exact ⟨⟨loopFree_putW ..,lf_mvL ..,lf_frmL ..,lf_frmL ..,hl⟩,
      SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..)
        (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) hc)))⟩

def inputs (xs ys : List Wd) := List.zipWith (fun x y => encodeTuple [x,y]) xs ys

theorem calls_law (N n m : ℕ) (xs ys : List Wd) (rest : Wd) (s : Store 42)
    (hlen : xs.length=ys.length) (hx : ∀ x ∈ xs,x.length=n) (hy : ∀ y ∈ ys,y.length=m)
    (hn : 2*n+2*m+2 ≤ N) (hraw : (s 9).length ≤ N)
    (h2 : s 2 = ys.flatten++rest) (h3 : s 3 = []) (h4 : s 4 = []) (h5 : s 5 = []) :
    run (calls N m xs) s 41 = s 41 ++ encodeTuple (inputs xs ys ++ [s 9]) := by
  induction xs generalizing ys s with
  | nil =>
    cases ys with
    | nil => simpa [calls,inputs] using run_frmL (41:Fin 42) N [9] s (by decide) (by decide) (by simpa using hraw)
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hyl := hy y (.head ..)
      have hxl := hx x (.head ..)
      have ht : (s 2).take m = y := by rw [h2,List.flatten_cons,List.append_assoc,← hyl,List.take_left]
      have hd : (s 2).drop m = ys.flatten++rest := by rw [h2,List.flatten_cons,List.append_assoc,← hyl,List.drop_left]
      simp only [calls,run_seq,run_putW,run_mvL (by decide : (4 : Fin 42) ≠ 2)]
      rw [run_frmL_full 5 N [3,4] _ (by decide) (by decide) (by simp [Function.update_apply,ht,h3,h4,hyl,hxl];omega)]
      rw [run_frmL_full 41 N [5] _ (by decide) (by decide) (by
        simp [clrL,Function.update_apply,ht,h3,h4,h5,hxl,hyl,encodeTuple_cons,encodeTuple_nil];omega)]
      rw [ih ys _ (by simpa using hlen) (fun x hx' => hx x (.tail _ hx')) (fun y hy' => hy y (.tail _ hy'))
        (by simpa [clrL,Function.update_apply] using hraw) (by simp [clrL,Function.update_apply,hd])
        (by simp [clrL,Function.update_apply]) (by simp [clrL,Function.update_apply]) (by simp [clrL,Function.update_apply])]
      simp [inputs,clrL,Function.update_apply,h3,h4,h5,ht,encodeTuple_cons,List.append_assoc,encodeTuple_nil]

def budget (p : PRF.Params) (u v : ℕ) :=
  16*((PRG.paramsWord (PRFOutputBlocks.params 0 p (u+v))).length+(u+v)*p.outLen+p.inLen+p.outLen+1)

def aliceWords {u v n : ℕ} (ids : Index u v → BitString n) := List.ofFn fun i : Fin u => PRF.funWord (ids (.inl i))
def leftTags {u v m : ℕ} (z : Index u v → BitString m) := List.ofFn fun i : Fin u => PRF.funWord (z (.inl i))
def flat {u v m : ℕ} (z : Index u v → BitString m) :=
  PRF.funWord (PRFOutputBlocks.flattenEquiv (u+v) m (z ∘ finSumFinEquiv.symm))

theorem flat_eq {u v m : ℕ} (z : Index u v → BitString m) :
    flat z = (leftTags z).flatten ++ (List.ofFn fun i : Fin v => PRF.funWord (z (.inr i))).flatten := by
  simp [flat,PRFOutputBlocks.flatten_eq,List.ofFn_add,leftTags,Function.comp_def]
  congr 2; funext i; change PRF.funWord (z (finSumFinEquiv.symm (Fin.castAdd v i))) = _;simp

noncomputable def prep {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) :=
  let N := budget p u v
  parseM [1,2] (.prim (.copy 9 2) ⨾ calls N p.outLen (aliceWords ids)) N N

theorem prep_run {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (z : Index u v → BitString p.outLen) :
    (prep p ids).run (packed p z) =
      PMF.pure (encodeTuple (inputs (aliceWords ids) (leftTags z) ++ [flat z])) := by
  let N := budget p u v
  let pw := PRG.paramsWord (PRFOutputBlocks.params 0 p (u+v))
  have hflat : (flat z).length = (u+v)*p.outLen := PRF.funWord_length _
  have hf := flags N p.outLen (aliceWords ids)
  change (parseM _ _ N N).run (encodeTuple [pw,flat z]) = _
  rw [run_parseM [1,2] (by unfold Reserved;decide) (.prim (.copy 9 2) ⨾ calls N p.outLen (aliceWords ids)) ⟨trivial,hf.1⟩
    (SchnorrM.SchnorrImpl.cf_seq rfl hf.2) _ _ [pw,flat z] rfl
    (by simp [pw,N,budget,hflat];omega) (by simp [pw,N,budget,hflat,encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [run_seq,run_prim,Prim.apply]
  rw [calls_law N p.inLen p.outLen (aliceWords ids) (leftTags z) (List.ofFn fun i : Fin v => PRF.funWord (z (.inr i))).flatten _
    (by simp [aliceWords,leftTags]) (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact PRF.funWord_length _)
    (by intro y hy; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy;exact PRF.funWord_length _)
    (by dsimp [N,budget];omega) (by simp [ld,updApp,hflat,N,budget];omega)
    (by simp [ld,updApp,flat_eq z]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp])]
  simp [ld,updApp]

theorem count (N n m : ℕ) (xs : List Wd) (hx : ∀ x ∈ xs,x.length=n) :
    pcount (calls N m xs) ≤ (xs.length+1)*(40*N+n+4*m+20) := by
  induction xs with
  | nil => simp [calls,pcount_frmL];omega
  | cons x xs ih =>
    have h := ih (fun y hy => hx y (.tail _ hy))
    have hl := hx x (.head ..)
    simp only [calls,pcount,pcount_putW,pcount_mvL,pcount_frmL,List.length_cons,List.length_nil] at *
    rw [Nat.succ_mul (xs.length+1)]
    omega

def prepCost (p : PRF.Params) (u v : ℕ) := let N := budget p u v
  KM*(20*N+10+(u+1)*(40*N+p.inLen+4*p.outLen+20))^2

theorem prep_cost {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) :
    (prep p ids).cost ≤ prepCost p u v := by
  let N := budget p u v
  have hc := count N p.inLen p.outLen (aliceWords ids) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact PRF.funWord_length _)
  simp only [aliceWords,List.length_ofFn] at hc
  apply (cost_parseM_le [1,2] (show (.prim (.copy 9 2) ⨾ calls N p.outLen (aliceWords ids)).LoopFree from ⟨trivial,(flags ..).1⟩) _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  change N+2*(8*N+2)+pcount (.prim (.copy 9 2) ⨾ calls N p.outLen (aliceWords ids))+_ ≤ _
  dsimp only [prepCost,pcount,aliceWords,N] at *
  omega

end Foundations.IntersectionBatch

import Definitions.Def_Foundations_PasswordMoves
import Definitions.Def_Foundations_PasswordChannels

namespace Foundations.PasswordChallenge
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP GGMHM ElGamalM PasswordMoves
abbrev Word := List Bool
def inCap (p : ID.Params) (n m : ℕ) := paramLen p+2*m+2*n+2
def carryCap (n m : ℕ) := 2*n+2*m+3
def negative (n : ℕ) := frame (List.replicate n false) ++ [false]
def yesP (a m : ℕ) : Prog 42 :=
  dropL 0 a ⨾ mvL 1 0 (2*m+1) ⨾ .prim (.copy 41 0) ⨾ .prim (.snoc 41 true) ⨾ mvL 41 1 (2*m+1)
def prepareP (a n m : ℕ) : Prog 42 :=
  .prim (.copy 2 0) ⨾ dropL 2 (a+2*m+2*n+1) ⨾ putW 3 [false] ⨾ .prim (.eq 2 3 4) ⨾
  .ifBit 4 (yesP a m) (putW 41 (negative n))
def result (b : Bool) := encodeTuple [[],encBit b]
def postP (m : ℕ) : Prog 42 :=
  mvL 1 0 (2*m+1) ⨾ .ifBit 0
    (.prim (.tail 0) ⨾ .prim (.eq 1 0 2) ⨾ .ifBit 2 (putW 41 (result true)) (putW 41 (result false)))
    (putW 41 (result false))
noncomputable def prep (p : ID.Params) (n m : ℕ) := boundedM (prepareP (paramLen p) n m) (inCap p n m)
noncomputable def post (m : ℕ) := boundedM (postP m) (4*m+3)
noncomputable def verifier (p : ID.Params) (n m : ℕ) (hash : Machine) :=
  (prep p n m).andThenLin ((Carry.onFirst hash (carryCap n m)).andThenLin (post m))

theorem ys (a m : ℕ) : (yesP a m).LoopFree ∧ (yesP a m).CoinFree := by
  refine ⟨⟨lf_dropL ..,lf_mvL ..,trivial,trivial,lf_mvL ..⟩,?_⟩
  have h := cf_dropL (0:Fin 42) a
  have j := cf_mvL (1:Fin 42) 0 (2*m+1)
  have k := cf_mvL (41:Fin 42) 1 (2*m+1)
  simp only [Prog.CoinFree] at *; simp [yesP,coinFreeB,h,j,k]
theorem ps (a n m : ℕ) : (prepareP a n m).LoopFree ∧ (prepareP a n m).CoinFree := by
  refine ⟨⟨trivial,lf_dropL ..,loopFree_putW ..,trivial,(ys ..).1,loopFree_putW ..⟩,?_⟩
  have h := cf_dropL (2:Fin 42) (a+2*m+2*n+1)
  have j := coinFree_putW (3:Fin 42) [false]
  have k := (ys a m).2
  have l := coinFree_putW (41:Fin 42) (negative n)
  simp only [Prog.CoinFree] at *; simp only [prepareP,coinFreeB,h,j,k,l,Bool.true_and]
theorem os (m : ℕ) : (postP m).LoopFree ∧ (postP m).CoinFree := by
  refine ⟨⟨lf_mvL ..,⟨trivial,trivial,loopFree_putW ..,loopFree_putW ..⟩,loopFree_putW ..⟩,?_⟩
  have h := cf_mvL (1:Fin 42) 0 (2*m+1)
  have j := coinFree_putW (41:Fin 42) (result true)
  have k := coinFree_putW (41:Fin 42) (result false)
  simp only [Prog.CoinFree] at *; simp only [postP,coinFreeB,h,j,k,Bool.true_and]

theorem prep_run (p : ID.Params) (n m : ℕ) (vk w : Word) (hm : vk.length=m) :
    (prep p n m).run (encodeTuple [ID.paramsWord p,vk,w]) = PMF.pure
      (if w.length=n then frame w ++ true :: frame vk else negative n) := by
  let x := encodeTuple [ID.paramsWord p,vk,w]
  let a := paramLen p
  let N := inCap p n m
  have hx : x = frame (ID.paramsWord p) ++ frame vk ++ frame w := by simp [x,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  have hl : x.length = a+2*m+2*w.length+2 := by simp [hx,a,paramLen,hm];omega
  have i : a+2*m+2*n+1+1=N := by simp [N,a,inCap]
  have test : (x.take (N+1)).drop (a+2*m+2*n+1) = [false] ↔ w.length=n := by
    constructor
    · intro eq
      have l := congrArg List.length eq
      simp only [List.length_drop,List.length_take,List.length_cons,List.length_nil,hl] at l
      omega
    · intro h
      have hlen : x.length = N := by omega
      rw [List.take_of_length_le (by omega : x.length ≤ N+1),hx]
      have hw : a+2*m+2*n+1 = ((frame (ID.paramsWord p) ++ frame vk) ++ w.flatMap (fun b => [true,b])).length := by
        simp [a,paramLen,hm,h,List.length_flatMap]; omega
      rw [hw]; change (((frame (ID.paramsWord p) ++ frame vk) ++ (w.flatMap (fun b => [true,b]) ++ [false])).drop _) = _
      rw [← List.append_assoc,List.drop_left]
  change (prep p n m).run x = _
  rw [prep,run_boundedM _ (ps ..).1 (ps ..).2]
  change PMF.pure ((prepareP a n m).run (inputStore 0 (x.take (N+1))) 41) = _
  simp only [prepareP,run_seq,run_prim,run_dropL,run_putW,run_ifBit,Prim.apply]
  by_cases hw : w.length=n
  · have hle : x.length ≤ N+1 := by omega
    have ht := test.mpr hw
    simp only [List.take_of_length_le hle] at ht
    have hv : (frame vk).length = 2*m+1 := by simp [hm]
    simp [inputStore,hw,List.take_of_length_le hle,ht,Function.update_apply]
    simp only [yesP,run_seq,run_dropL,run_mvL (show (1:Fin 42) ≠ 0 by decide),
      run_mvL (show (41:Fin 42) ≠ 1 by decide),run_prim,Prim.apply]
    simp [Function.update_apply,hx,a,paramLen,← hv,List.append_assoc]
    rw [List.take_of_length_le (by simp)]
  · have ht := test.not.mpr hw
    simp [inputStore,hw,ht,run_putW,Function.update_apply]

theorem post_run (m : ℕ) (h : Word) (hl : h.length=m) (tail : Word) (ht : tail.length ≤ 2*m+2) :
    (post m).run (frame h ++ tail) = PMF.pure (result (decide (tail = true :: frame h))) := by
  have hh : (frame h).length = 2*m+1 := by simp [hl]
  rw [post,run_boundedM _ (os _).1 (os _).2,List.take_of_length_le (by simp [hl]; omega)]
  cases tail with
  | nil =>
    have hdrop : (frame h).drop (2*h.length+1) = [] := List.drop_eq_nil_iff.mpr (by simp)
    simp [postP,run_seq,run_mvL (show (1:Fin 42) ≠ 0 by decide),← hh,run_ifBit,inputStore,run_putW,hdrop]
  | cons bit t =>
    cases bit <;> simp [postP,run_seq,run_mvL (show (1:Fin 42) ≠ 0 by decide),← hh,run_ifBit,
      inputStore,run_putW,run_prim,Prim.apply,eq_comm] <;> split <;> simp_all

theorem verifier_run (p : ID.Params) (n m : ℕ) (hash : Machine) (digest : Word → Word)
    (law : ∀ w, w.length=n → hash.run w = PMF.pure (digest w))
    (width : ∀ w, w.length=n → (digest w).length=m) (vk w : Word) (hv : vk.length=m) :
    (verifier p n m hash).run (encodeTuple [ID.paramsWord p,vk,w]) =
      PMF.pure (result (PasswordChannels.validGuess n digest vk w)) := by
  rw [verifier,Machine.run_andThenLin,prep_run _ _ _ _ _ hv,PMF.pure_bind]
  by_cases h : w.length=n
  · rw [if_pos h,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (by simp [carryCap,h,hv]; omega),
      law w h,PMF.pure_map,PMF.pure_bind,post_run _ _ (width w h) _ (by simp [hv])]
    have inj : frame vk = frame (digest w) ↔ vk = digest w := ⟨fun e => by simpa using congrArg unframe e,congrArg frame⟩
    simp [PasswordChannels.validGuess,h,eq_comm,inj]
  · rw [if_neg h,negative,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (by simp [carryCap];omega),
      law _ (by simp),PMF.pure_map,PMF.pure_bind,post_run _ _ (width _ (by simp)) _ (by simp)]
    simp [PasswordChannels.validGuess,h]

def wrapperBound (p : ID.Params) (n m : ℕ) :=
  let C := KM+6*3^42*65*241
  let L := inCap p n m
  let A := C*(L + (prepareP (paramLen p) n m).pcount + 2)^2
  let B := C*(4*m+3 + (postP m).pcount +2)^2
  500000*A*(500000*Carry.onFirstFactor (carryCap n m)*B)

theorem verifier_cost (p : ID.Params) (n m : ℕ) (hash : Machine) :
    (verifier p n m hash).cost ≤ wrapperBound p n m * hash.cost := by
  unfold verifier wrapperBound
  calc
    _ ≤ 500000*(prep p n m).cost*((Carry.onFirst hash (carryCap n m)).andThenLin (post m)).cost := Machine.cost_andThenLin_le_mul .. 
    _ ≤ _ := by
      have h1 := cost_boundedM_le _ (ps (paramLen p) n m).1 (inCap p n m)
      have h2 := cost_boundedM_le _ (os m).1 (4*m+3)
      have h3 := Machine.cost_andThenLin_le_mul (Carry.onFirst hash (carryCap n m)) (post m)
      have h4 := Carry.cost_onFirst_le hash (carryCap n m)
      unfold prep
      calc
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h1) h3
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h4) h2)
        _ = _ := by ring

end Foundations.PasswordChallenge

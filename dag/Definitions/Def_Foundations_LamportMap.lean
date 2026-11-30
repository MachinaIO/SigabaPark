import Definitions.Def_Foundations_LamportTapeHandler
import Definitions.Def_Foundations_Impl_GGM_HMain
import Definitions.Def_Foundations_MachineLoop

/-!
# Re-entering the one-way machine for Lamport public-key generation

The loop carries an auxiliary word, the unprocessed key frames, and the frames
of the public values produced so far. Each round calls the same evaluation
machine, appends its result frame, and prepares the next input from the first
remaining key frame. The finisher returns the auxiliary word and the public
values. The loop and both glue programs have fixed cost exponents.
-/

namespace Foundations.LamportMap

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def state (pw a : List Bool) (xs ys : List (List Bool)) : List Bool :=
  encodeTuple [encodeTuple [pw,xs.headD []], a, encodeTuple xs.tail, encodeTuple ys]

def bound (pw a : List Bool) (n K : ℕ) : ℕ :=
  20 * (pw.length + a.length + (K+1)*(2*n+1) + 1)

def nextP (n : ℕ) : Prog 42 :=
  .ifBlank 3 (Prog.nop 5) (rdN 5 3 39 (n+1))

def stepP (pw : List Bool) (n B : ℕ) : Prog 42 :=
  mvL 4 1 (2*n+1) ⨾ nextP n ⨾ putW 6 pw ⨾ frmL 7 B [6,5] ⨾ frmL 41 B [7,2,3,4]

abbrev fields : List (Fin 42) := [1,2,3,4]

noncomputable def stepM (pw : List Bool) (n N : ℕ) : Machine :=
  parseM fields (stepP pw n (N+1)) (N+1) N

noncomputable def finM (N : ℕ) : Machine := parseM fields (frmL 41 (N+1) [2,4]) (N+1) N

theorem step_lf (pw : List Bool) (n B : ℕ) : (stepP pw n B).LoopFree :=
  ⟨lf_mvL ..,⟨trivial,lf_rdN ..⟩,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩

theorem step_cf (pw : List Bool) (n B : ℕ) : (stepP pw n B).CoinFree := by
  have h1 := cf_mvL (4 : Fin 42) 1 (2*n+1)
  have h2 := cf_rdN (5 : Fin 42) 3 39 (n+1)
  have h3 := coinFree_putW (6 : Fin 42) pw
  have h4 := cf_frmL 7 B [6,5]
  have h5 := cf_frmL 41 B [7,2,3,4]
  simp only [Prog.CoinFree] at *
  simp [stepP,nextP,Prog.coinFreeB,Prog.nop,h1,h2,h3,h4,h5]

theorem next_run (n : ℕ) (xs : List (List Bool)) (s : Store 42)
    (h3 : s 3 = encodeTuple xs) (h5 : s 5 = []) (h39 : s 39 = [])
    (hw : ∀ x ∈ xs, x.length = n) :
    run (nextP n) s = Function.update (Function.update s 5 (xs.headD [])) 3 (encodeTuple xs.tail) := by
  cases xs with
  | nil =>
    simp only [nextP,run_ifBlank,h3,encodeTuple_nil,ite_true,run_nop,List.headD_nil,List.tail_nil]
    funext i
    by_cases a : i = 3 <;> by_cases b : i = 5 <;> simp_all [Function.update_apply,encodeTuple_nil]
  | cons x xs =>
    have h : encodeTuple (x :: xs) ≠ [] := by
      intro e
      have := congrArg List.length e
      simp [encodeTuple_cons,length_frame] at this
    simp only [nextP,run_ifBlank,h3,if_neg h]
    rw [run_rdN (by decide : (5 : Fin 42) ≠ 3) (by decide) (by decide) x (encodeTuple xs) _ _
      (by rw [h3,encodeTuple_cons]) h39 (by rw [hw x (by simp)];omega)]
    simp [h5]

theorem enc_append_one (ys : List (List Bool)) (y : List Bool) :
    encodeTuple (ys ++ [y]) = encodeTuple ys ++ MultiTapeTM.frame y := by
  induction ys with
  | nil => simp [encodeTuple_nil,encodeTuple_single]
  | cons x xs ih => simp only [List.cons_append,encodeTuple_cons,ih,List.append_assoc]

theorem reserves : Reserved fields := by unfold Reserved fields; decide

theorem step_run (pw a y : List Bool) (xs ys : List (List Bool)) (n K : ℕ)
    (hK : xs.length + ys.length + 1 ≤ K) (hy : y.length = n)
    (hw : ∀ z ∈ xs, z.length = n) (hw' : ∀ z ∈ ys, z.length = n) :
    let N := bound pw a n K
    (stepM pw n N).run (encodeTuple [MultiTapeTM.frame y,a,encodeTuple xs,encodeTuple ys]) =
      PMF.pure (state pw a xs (ys ++ [y])) := by
  let N := bound pw a n K
  let B := N+1
  let ws := [MultiTapeTM.frame y,a,encodeTuple xs,encodeTuple ys]
  let s := ld fields ws
  have lx := Glue.length_encodeTuple_eq xs n hw
  have ly := Glue.length_encodeTuple_eq ys n hw'
  have lh : (xs.headD []).length ≤ n := by cases xs with
    | nil => simp
    | cons x xs => simp [hw x (by simp)]
  have lh' : (xs.head?.getD []).length ≤ n := by cases xs <;> simpa using lh
  have lt : (encodeTuple xs.tail).length ≤ (encodeTuple xs).length := by
    cases xs <;> simp [encodeTuple_cons,encodeTuple_nil]
  have hx : xs.length*(2*n+1) + ys.length*(2*n+1) + (2*n+1) ≤ K*(2*n+1) := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right (2*n+1) hK
  have hlen : (encodeTuple ws).length ≤ N := by
    simp only [ws,PRFMAC.length_four,length_frame,hy,lx,ly,N,bound,Nat.add_mul]; omega
  have hws : ∀ w ∈ ws,w.length < B := fun w he =>
    Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ he).trans hlen)
  change (stepM pw n N).run (encodeTuple ws) = _
  rw [stepM,run_parseM _ reserves _ (step_lf ..) (step_cf ..) _ _ ws rfl hws hlen]
  change PMF.pure (run (stepP pw n B) s 41) = _
  let s1 := Function.update (Function.update s 4 (encodeTuple ys ++ MultiTapeTM.frame y)) 1 []
  have hm : run (mvL 4 1 (2*n+1)) s = s1 := by
    rw [run_mvL (by decide : (4 : Fin 42) ≠ 1)]
    have e : (MultiTapeTM.frame y).length = 2*n+1 := by rw [length_frame,hy]
    have take : (MultiTapeTM.frame y).take (2*n+1) = MultiTapeTM.frame y := by rw [← e,List.take_length]
    have drop : (MultiTapeTM.frame y).drop (2*n+1) = [] := by rw [← e,List.drop_length]
    simp [s,s1,ws,ld,updApp,take,drop]
  let s2 := Function.update (Function.update (Function.update s1 5 (xs.headD [])) 3
      (encodeTuple xs.tail)) 6 pw
  have hnx := next_run n xs s1 (by simp [s1,s,ws,ld,updApp,fields])
    (by simp [s1,s,ws,ld,updApp,fields]) (by simp [s1,s,ws,ld,updApp,fields]) hw
  rw [stepP,run_seq,hm,run_seq,hnx,run_seq,run_putW]
  change PMF.pure (run (frmL 41 B [7,2,3,4]) (run (frmL 7 B [6,5]) s2) 41) = _
  have hp : pw.length ≤ B := by dsimp [B,N,bound]; omega
  have hn : n ≤ B := by dsimp [B,N,bound]; rw [Nat.add_mul]; omega
  rw [run_frmL_full 7 B [6,5] s2 (by decide) (by decide) (by
    intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> simp [s2] <;> omega)]
  let s3 := Function.update (clrL s2 [6,5]) 7 (encodeTuple [pw,xs.headD []])
  have e7 : s2 7 ++ encodeTuple ([6,5].map s2) = encodeTuple [pw,xs.headD []] := by
    simp [s2,s1,s,ws,ld,updApp,fields]
  rw [e7]
  change PMF.pure (run (frmL 41 B [7,2,3,4]) s3 41) = _
  rw [run_frmL 41 B [7,2,3,4] s3 (by decide) (by decide) (by
    intro j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    all_goals simp [s3,s2,s1,s,fields,ws,ld,updApp,clrL,PRFMAC.length_two,B,N,bound,
      length_frame,hy,Nat.add_mul] <;> omega)]
  simp [state,s3,s2,s1,s,fields,ws,ld,updApp,clrL,enc_append_one]

theorem state_length (pw a : List Bool) (xs ys : List (List Bool)) (n K : ℕ)
    (hK : xs.length + ys.length ≤ K) (hw : ∀ z ∈ xs, z.length = n)
    (hw' : ∀ z ∈ ys, z.length = n) : (state pw a xs ys).length ≤ bound pw a n K := by
  have h := Nat.mul_le_mul_right (2*n+1) hK
  rw [Nat.add_mul] at h
  have ly := Glue.length_encodeTuple_eq ys n hw'
  have lx := Glue.length_encodeTuple_eq xs n hw
  cases xs with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at h
    simp [state,encodeTuple_nil,PRFMAC.length_four,PRFMAC.length_two,bound,Nat.add_mul,ly]; omega
  | cons x xs =>
    have hx := hw x (by simp)
    have lt := Glue.length_encodeTuple_eq xs n (fun z hz => hw z (by simp [hz]))
    simp [state,PRFMAC.length_four,PRFMAC.length_two,hx,lt,ly,bound,Nat.add_mul]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at h
    omega

theorem fin_run (pw a : List Bool) (ys : List (List Bool)) (n K : ℕ) (hK : ys.length ≤ K)
    (hw : ∀ y ∈ ys,y.length = n) :
    (finM (bound pw a n K)).run (state pw a [] ys) = PMF.pure (encodeTuple [a,encodeTuple ys]) := by
  let ws := [encodeTuple [pw,[]], a, encodeTuple [], encodeTuple ys]
  let N := bound pw a n K
  have h : (encodeTuple ws).length ≤ N := state_length pw a [] ys n K (by simpa using hK) (by simp) hw
  have hws : ∀ w ∈ ws,w.length < N+1 := fun w he =>
    Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ he).trans h)
  change (finM N).run (encodeTuple ws) = _
  rw [finM,run_parseM _ reserves _ (lf_frmL ..) (cf_frmL ..) _ _ ws rfl hws h,
    run_frmL _ _ _ _ (by decide) (by decide) (by
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [ws,ld,updApp] <;>
        exact Nat.le_of_lt (hws _ (by simp [ws])))]
  simp [ws,ld,updApp]

/-- Re-enter the same evaluator K times with a fixed tape count for the glue. -/
noncomputable def machine (G : Machine) (pw : List Bool) (n N K : ℕ) : Machine :=
  MLoop.loopMachine G (stepM pw n N) (finM N) N K

/-- Kernel used only to describe a single round on a framed state. -/
noncomputable def kernel (G R : Machine) (z : List Bool) : PMF (List Bool) :=
  let ws := Glue.decL z
  (G.run (ws.headD [])).bind fun w => R.run (encodeTuple (w :: ws.tail))

theorem map_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hn : 0 < p.len)
    (a : List Bool) (xs : List (List Bool)) (hw : ∀ x ∈ xs,x.length = p.len) :
    let pw := owPw p k
    let N := bound pw a p.len xs.length
    (machine (g.machine IterOneWay.Alg.eval) pw p.len N xs.length).run (state pw a xs []) =
      PMF.pure (encodeTuple [a,encodeTuple (xs.map f)]) := by
  let pw := owPw p k
  let K := xs.length
  let N := bound pw a p.len K
  let G := g.machine IterOneWay.Alg.eval
  let R := stepM pw p.len N
  let S := kernel G R
  let Inv (j : ℕ) (z : List Bool) := ∃ (us ys : List (List Bool)), us.length = j ∧
    us.length+ys.length ≤ K ∧ (∀ u ∈ us,u.length = p.len) ∧ (∀ y ∈ ys,y.length = p.len) ∧
    z = state pw a us ys
  have one (x : List Bool) (us ys : List (List Bool)) (hK : us.length+ys.length+1 ≤ K)
      (hx : x.length = p.len) (hu : ∀ u ∈ us,u.length = p.len) (hy : ∀ y ∈ ys,y.length = p.len) :
      S (state pw a (x::us) ys) = PMF.pure (state pw a us (ys++[f x])) := by
    simp only [S,kernel,state,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons]
    rw [← PMF.bind_const (G.run (encodeTuple [pw,x])) (PMF.pure _)]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    rw [out_g p k g f hf hfl hn x hx w hw]
    exact step_run pw a (f x) us ys p.len K hK (hfl x hx) hu hy
  have hr : ∀ j z, Inv (j+1) z → ∃ u rest,z = MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun w => R.run (MultiTapeTM.frame w ++ rest)) = S z := by
    rintro j z ⟨us,ys,_,_,_,_,rfl⟩
    refine ⟨_,_,encodeTuple_cons ..,?_⟩
    simp only [S,kernel,state,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons]
    rfl
  have hi : ∀ j z, Inv (j+1) z → ∀ y ∈ (S z).support, Inv j y := by
    rintro j z ⟨us,ys,hj,hK,hu,hy,rfl⟩ y h
    cases us with
    | nil => simp at hj
    | cons x us =>
      have hx := hu x (by simp)
      have ht : ∀ x ∈ us,x.length = p.len := fun z hz => hu z (by simp [hz])
      simp only [List.length_cons] at hK hj
      rw [one x us ys (by omega) hx ht hy,PMF.mem_support_pure_iff] at h
      refine ⟨us,ys++[f x],by omega,by simp;omega,ht,?_,h⟩
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hy z hz
      · simpa [(List.mem_singleton.mp hz)] using hfl x hx
  have hk (us ys : List (List Bool)) (hK : us.length+ys.length ≤ K)
      (hu : ∀ u ∈ us,u.length = p.len) (hy : ∀ y ∈ ys,y.length = p.len) :
      Iterate.kpow S us.length (state pw a us ys) = PMF.pure (state pw a [] (ys ++ us.map f)) := by
    induction us generalizing ys with
    | nil => simp [Iterate.kpow]
    | cons x us ih =>
      have hx := hu x (by simp)
      have ht : ∀ x ∈ us,x.length = p.len := fun z hz => hu z (by simp [hz])
      simp only [List.length_cons] at hK ⊢
      change (S (state pw a (x::us) ys)).bind (Iterate.kpow S us.length) = _
      rw [one x us ys (by omega) hx ht hy,PMF.pure_bind,
        ih (ys++[f x]) (by simp; omega) ht (by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hy z hz
          · simpa [(List.mem_singleton.mp hz)] using hfl x hx)]
      simp
  change (MLoop.loopMachine G R (finM N) N K).run _ = _
  rw [MLoop.run_loopMachine S Inv hr hi N K _ ⟨xs,[],rfl,by simp [K],hw,by simp,rfl⟩
    (state_length pw a xs [] p.len K (by simp [K]) hw (by simp)),
    hk xs [] (by simp [K]) hw (by simp),PMF.pure_bind,List.nil_append]
  exact fin_run pw a (xs.map f) p.len K (by simp [K]) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hfl x (hw x hx))

/-- Explicit bounds for the two fixed-tape glue machines. -/
def stepCost (pw : List Bool) (n N : ℕ) : ℕ :=
  KM * (N + 4*(8*(N+1)+2) + (2*(2*n+1)+1 + (8*(n+1)+4) + (pw.length+1) +
    (2*(5*(N+1)+2)+1) + (4*(5*(N+1)+2)+1)) + 2)^2

def finCost (N : ℕ) : ℕ :=
  KM * (N + 4*(8*(N+1)+2) + (2*(5*(N+1)+2)+1) + 2)^2

theorem step_cost (pw : List Bool) (n N : ℕ) : (stepM pw n N).cost ≤ stepCost pw n N := by
  have h := cost_parseM_le fields (step_lf pw n (N+1)) (N+1) N
  simp only [fields,List.length_cons,List.length_nil,stepP,pcount,pcount_mvL,nextP,Prog.nop,
    pcount_putW,pcount_frmL,pcount_rdN] at h
  apply h.trans (le_of_eq ?_)
  unfold stepCost
  ring

theorem fin_cost (N : ℕ) : (finM N).cost ≤ finCost N := by
  simpa [finM,finCost,fields,pcount_frmL] using
    cost_parseM_le fields (lf_frmL 41 (N+1) [2,4]) (N+1) N

/-- No parameter is in an exponent. The factor multiplying the sixth power of
the evaluator cost is a fixed polynomial in the buffer size, key count,
parameter-word length and key-word length. -/
theorem machine_cost (G : Machine) (pw : List Bool) (n N K : ℕ) :
    (machine G pw n N K).cost ≤
      KL * (N+K+stepCost pw n N+finCost N+1)^8 * G.cost^6 := by
  have hl := MLoop.cost_loopMachine_le_pow G (stepM pw n N) (finM N) N K
  apply hl.trans
  apply Nat.mul_le_mul_right
  apply (loopC_le _ _ _ _).trans
  gcongr
  · exact step_cost pw n N
  · exact fin_cost N

/-- At word length zero all public values are empty. This branch also handles
evaluators whose default decoding yields the empty word on malformed raw output. -/
def zeroP (K B : ℕ) : Prog 42 := putW 4 (List.replicate K false) ⨾ frmL 41 B [2,4]

noncomputable def allMachine (G : Machine) (pw : List Bool) (n N K : ℕ) : Machine :=
  if n = 0 then parseM fields (zeroP K (N+1)) (N+1) N else machine G pw n N K

theorem zero_lf (K B : ℕ) : (zeroP K B).LoopFree := ⟨loopFree_putW ..,lf_frmL ..⟩

theorem zero_cf (K B : ℕ) : (zeroP K B).CoinFree := by
  have h := coinFree_putW (4 : Fin 42) (List.replicate K false)
  have h' := cf_frmL 41 B [2,4]
  simp only [Prog.CoinFree] at *
  simp [zeroP,Prog.coinFreeB,h,h']

theorem encode_empty_map (xs : List (List Bool)) (h : ∀ x ∈ xs,x = []) :
    encodeTuple xs = List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encodeTuple_cons,h x (by simp),ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem all_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len)
    (a : List Bool) (xs : List (List Bool)) (hw : ∀ x ∈ xs,x.length = p.len) :
    let pw := owPw p k
    let N := bound pw a p.len xs.length
    (allMachine (g.machine IterOneWay.Alg.eval) pw p.len N xs.length).run (state pw a xs []) =
      PMF.pure (encodeTuple [a,encodeTuple (xs.map f)]) := by
  by_cases hn : p.len = 0
  · let pw := owPw p k
    let N := bound pw a p.len xs.length
    let ws := [encodeTuple [pw,xs.headD []],a,encodeTuple xs.tail,encodeTuple []]
    have h : (encodeTuple ws).length ≤ N := state_length pw a xs [] p.len xs.length (by simp) hw (by simp)
    have hh : ∀ w ∈ ws,w.length < N+1 := fun w he =>
      Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ he).trans h)
    have hc : xs.length ≤ N+1 := by simp [N,bound,hn]; omega
    have he : encodeTuple (xs.map f) = List.replicate xs.length false := by
      rw [encode_empty_map,List.length_map]
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact List.length_eq_zero_iff.mp ((hfl x (hw x hx)).trans hn)
    change (allMachine _ pw p.len N xs.length).run (encodeTuple ws) = _
    rw [allMachine,if_pos hn,run_parseM _ reserves _ (zero_lf ..) (zero_cf ..) _ _ ws rfl hh h,
      zeroP,run_seq,run_putW,run_frmL _ _ _ _ (by decide) (by decide) (by
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl
        · simp [ld,updApp,ws]; exact Nat.le_of_lt (hh a (by simp [ws]))
        · simpa using hc)]
    simp [ld,updApp,ws,he]
  · simpa [allMachine,hn] using map_run p k g f hf hfl (Nat.pos_of_ne_zero hn) a xs hw

theorem all_cost (G : Machine) (pw : List Bool) (n N K : ℕ) :
    (allMachine G pw n N K).cost ≤
      (KM * (N + 4*(8*(N+1)+2) + ((K+1)+(2*(5*(N+1)+2)+1)) + 2)^2 +
        KL * (N+K+stepCost pw n N+finCost N+1)^8) * G.cost^6 := by
  unfold allMachine
  split
  · have h := cost_parseM_le fields (zero_lf K (N+1)) (N+1) N
    simp only [fields,List.length_cons,List.length_nil,zeroP,pcount,pcount_putW,pcount_frmL,
      List.length_replicate] at h
    refine h.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ ?_))
    exact pow_pos G.one_le_cost _
  · exact (machine_cost G pw n N K).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end Foundations.LamportMap

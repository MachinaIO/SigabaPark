import Definitions.Def_Foundations_WinternitzChainU
import Definitions.Def_Foundations_Winternitz_EncoderMachine

/-! # Batched evaluation of variable-depth Winternitz chains

The outer loop re-enters one chain machine for each job. The remaining jobs
and the completed output frames occupy separate tapes and may have different
word lengths. The carried auxiliary word is returned with the results.
-/
namespace Foundations.WinternitzBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def state (a : List Bool) (xs ys : List (List Bool)) :=
  encodeTuple [xs.headD [],a,encodeTuple xs.tail,encodeTuple ys]

def cap (l w K : ℕ) := 20*(l+(K+1)*(2*w+1)+1)

def step (w B : ℕ) : Prog 42 :=
  mvL 4 1 (2*w+1) ⨾ LamportMap.nextP w ⨾ frmL 41 B [5,2,3,4]

noncomputable def stepM (w N : ℕ) := parseM LamportMap.fields (step w (N+1)) (N+1) N

theorem lf (w B : ℕ) : (step w B).LoopFree :=
  ⟨lf_mvL ..,⟨trivial,lf_rdN ..⟩,lf_frmL ..⟩

theorem cf (w B : ℕ) : (step w B).CoinFree := by
  have h1 := cf_mvL (4 : Fin 42) 1 (2*w+1)
  have h2 := cf_rdN (5 : Fin 42) 3 39 (w+1)
  have h3 := cf_frmL 41 B [5,2,3,4]
  simp only [Prog.CoinFree] at *
  simp [step,LamportMap.nextP,Prog.coinFreeB,Prog.nop,h1,h2,h3]

theorem next_run (w : ℕ) (xs : List (List Bool)) (s : Store 42)
    (h3 : s 3 = encodeTuple xs) (h5 : s 5 = []) (h39 : s 39 = [])
    (hw : ∀ x ∈ xs,x.length ≤ w) :
    run (LamportMap.nextP w) s =
      Function.update (Function.update s 5 (xs.headD [])) 3 (encodeTuple xs.tail) := by
  cases xs with
  | nil => exact LamportMap.next_run w [] s h3 h5 h39 (by simp)
  | cons x xs =>
    have h : encodeTuple (x::xs) ≠ [] := by
      intro he;have := congrArg List.length he;simp [encodeTuple_cons] at this
    rw [LamportMap.nextP,run_ifBlank,h3,if_neg h,
      run_rdN (by decide : (5 : Fin 42) ≠ 3) (by decide) (by decide) x (encodeTuple xs) _ _
        (by rw [h3,encodeTuple_cons]) h39 (Nat.lt_succ_of_le (hw x (by simp)))]
    simp [h5]

theorem length_state (a : List Bool) (xs ys : List (List Bool)) (l w K : ℕ)
    (ha : a.length≤l) (hK : xs.length+ys.length≤K)
    (hx : ∀ x∈xs,x.length≤w) (hy : ∀ y∈ys,y.length≤w) :
    (state a xs ys).length ≤ cap l w K := by
  have h := Nat.mul_le_mul_right (2*w+1) hK
  rw [Nat.add_mul] at h
  have ly := Glue.length_encodeTuple_le ys w hy
  cases xs with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at h
    simp [state,PRFMAC.length_four,encodeTuple_nil,cap,Nat.add_mul];omega
  | cons x xs =>
    have hx' := hx x (by simp)
    have lt := Glue.length_encodeTuple_le xs w (fun z hz => hx z (by simp [hz]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at h
    simp [state,PRFMAC.length_four,cap,Nat.add_mul];omega

theorem step_run (a y : List Bool) (xs ys : List (List Bool)) (l w K : ℕ)
    (ha : a.length≤l) (hK : xs.length+ys.length+1≤K) (hy : y.length≤w)
    (hx : ∀ z∈xs,z.length≤w) (hout : ∀ z∈ys,z.length≤w) :
    let N := cap l w K
    (stepM w N).run (encodeTuple [MultiTapeTM.frame y,a,encodeTuple xs,encodeTuple ys]) =
      PMF.pure (state a xs (ys++[y])) := by
  let N := cap l w K
  let ws := [MultiTapeTM.frame y,a,encodeTuple xs,encodeTuple ys]
  let s := ld LamportMap.fields ws
  have hm := Nat.mul_le_mul_right (2*w+1) hK
  simp only [Nat.add_mul,Nat.one_mul] at hm
  have lx := Glue.length_encodeTuple_le xs w hx
  have ly := Glue.length_encodeTuple_le ys w hout
  have hh : (encodeTuple ws).length≤N := by
    simp [ws,PRFMAC.length_four,N,cap,Nat.add_mul];omega
  have head : (xs.headD []).length≤w := by cases xs with
    | nil => simp
    | cons x xs => simpa using hx x (by simp)
  have head' : (xs.head?.getD []).length≤w := by cases xs <;> simpa using head
  have tail : (encodeTuple xs.tail).length≤(encodeTuple xs).length := by
    cases xs <;> simp [encodeTuple_cons]
  change (stepM w N).run (encodeTuple ws)=_
  rw [stepM,run_parseM _ LamportMap.reserves _ (lf ..) (cf ..) _ _ ws rfl
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hh)) hh]
  let s1 := Function.update (Function.update s 4 (encodeTuple ys ++ MultiTapeTM.frame y)) 1 []
  have hm : run (mvL 4 1 (2*w+1)) s=s1 := by
    rw [run_mvL (by decide : (4 : Fin 42) ≠ 1)]
    have hl : (MultiTapeTM.frame y).length≤2*w+1 := by simp;omega
    simp [s1,s,ws,ld,updApp,List.take_of_length_le hl,List.drop_eq_nil_of_le hl]
  let s2 := Function.update (Function.update s1 5 (xs.headD [])) 3 (encodeTuple xs.tail)
  have hn : run (LamportMap.nextP w) s1=s2 := next_run w xs s1
    (by simp [s1,s,ws,ld,updApp]) (by simp [s1,s,ws,ld,updApp]) (by simp [s1,s,ws,ld,updApp]) hx
  change PMF.pure (run (step w (N+1)) s 41)=_
  rw [step,run_seq,hm,run_seq,hn,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> simp only [s2,s1,Function.update_self] <;>
      simp [s,ws,ld,updApp,N,cap,Nat.add_mul] <;> omega)]
  simp [state,s2,s1,s,ws,ld,updApp,LamportMap.enc_append_one]

theorem fin_run (a : List Bool) (ys : List (List Bool)) (l w K : ℕ) (ha : a.length≤l)
    (hK : ys.length≤K) (hy : ∀ z∈ys,z.length≤w) :
    (LamportMap.finM (cap l w K)).run (state a [] ys) = PMF.pure (encodeTuple [a,encodeTuple ys]) := by
  let ws := [[],a,encodeTuple [],encodeTuple ys]
  have hh := length_state a [] ys l w K ha (by simpa using hK) (by simp) hy
  change (encodeTuple ws).length ≤ _ at hh
  change (LamportMap.finM _).run (encodeTuple ws)=_
  rw [LamportMap.finM,run_parseM _ LamportMap.reserves _ (lf_frmL ..) (cf_frmL ..) _ _ ws rfl
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hh)) hh,
    run_frmL _ _ _ _ (by decide) (by decide) (by
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl <;> simp [ws,ld,updApp] <;>
        exact Nat.le_succ_of_le ((LamportTapeHandler.component_le ws _ (by simp [ws])).trans hh))]
  simp [ws,ld,updApp]

noncomputable def machine (G : Machine) (l w K : ℕ) :=
  let N := cap l w K
  MLoop.loopMachine G (stepM w N) (LamportMap.finM N) N K

theorem run_jobs {α : Type} (G : Machine) (job result : α → List Bool)
    (good : α → Prop) (a : List Bool) (js : List α) (l w K : ℕ)
    (ha : a.length≤l) (hK : js.length=K) (hg : ∀ z∈js,good z)
    (hj : ∀ z,good z → (job z).length≤w) (ho : ∀ z,good z → (result z).length≤w)
    (hG : ∀ z,good z → G.run (job z)=PMF.pure (MultiTapeTM.frame (result z))) :
    (machine G l w K).run (state a (js.map job) []) = PMF.pure (encodeTuple [a,encodeTuple (js.map result)]) := by
  let N := cap l w K
  let R := stepM w N
  let S := LamportMap.kernel G R
  let Inv (j : ℕ) (z : List Bool) := ∃ (us : List α) (ys : List (List Bool)), us.length=j ∧
    us.length+ys.length≤K ∧ (∀ u∈us,good u) ∧ (∀ y∈ys,y.length≤w) ∧ z=state a (us.map job) ys
  have hw (us : List α) (hu : ∀ u∈us,good u) : ∀ x∈us.map job,x.length≤w := by
    intro x hx;obtain ⟨u,hum,rfl⟩ := List.mem_map.mp hx;exact hj _ (hu _ hum)
  have one (x : α) (us : List α) (ys : List (List Bool)) (hk : us.length+ys.length+1≤K)
      (hx : good x) (hu : ∀ u∈us,good u) (hy : ∀ y∈ys,y.length≤w) :
      S (state a ((x::us).map job) ys)=PMF.pure (state a (us.map job) (ys++[result x])) := by
    simp only [S,LamportMap.kernel,state,List.map_cons,List.headD_cons,List.tail_cons,
      Glue.decL_encodeTuple,hG x hx,PMF.pure_bind]
    exact step_run a (result x) _ ys l w K ha (by simpa using hk) (ho _ hx) (hw _ hu) hy
  have hr : ∀ j z,Inv (j+1) z → ∃ u rest,z=MultiTapeTM.frame u ++ rest ∧
      ((G.run u).bind fun b => R.run (MultiTapeTM.frame b ++ rest))=S z := by
    rintro j z ⟨us,ys,_,_,_,_,rfl⟩
    refine ⟨_,_,encodeTuple_cons ..,?_⟩
    simp only [S,LamportMap.kernel,state,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons]
    rfl
  have hi : ∀ j z,Inv (j+1) z → ∀ y∈(S z).support,Inv j y := by
    rintro j z ⟨us,ys,hl,hk,hu,hy,rfl⟩ y h
    cases us with
    | nil => simp at hl
    | cons x us =>
      have hx := hu x (by simp)
      have ht : ∀ z∈us,good z := fun z hz => hu z (by simp [hz])
      simp only [List.length_cons] at hk hl
      rw [one x us ys (by omega) hx ht hy,PMF.mem_support_pure_iff] at h
      refine ⟨us,ys++[result x],by omega,by simp;omega,ht,?_,h⟩
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hy z hz
      · simpa [(List.mem_singleton.mp hz)] using ho x hx
  have hk (us : List α) (ys : List (List Bool)) (hl : us.length+ys.length≤K)
      (hu : ∀ z∈us,good z) (hy : ∀ y∈ys,y.length≤w) :
      Iterate.kpow S us.length (state a (us.map job) ys) =
        PMF.pure (state a [] (ys++us.map result)) := by
    induction us generalizing ys with
    | nil => simp [Iterate.kpow]
    | cons x us ih =>
      have hx := hu x (by simp)
      have ht : ∀ z∈us,good z := fun z hz => hu z (by simp [hz])
      simp only [List.length_cons] at hl ⊢
      change (S (state a ((x::us).map job) ys)).bind (Iterate.kpow S us.length)=_
      rw [one x us ys (by omega) hx ht hy,PMF.pure_bind,ih (ys++[result x]) (by simp;omega) ht (by
        intro z hz;rcases List.mem_append.mp hz with hz|hz
        · exact hy z hz
        · simpa [(List.mem_singleton.mp hz)] using ho x hx)]
      simp
  change (MLoop.loopMachine G R (LamportMap.finM N) N K).run _=_
  rw [MLoop.run_loopMachine S Inv hr hi N K _ ⟨js,[],hK,by simp [hK],hg,by simp,rfl⟩
    (length_state a _ [] l w K ha (by simp [hK]) (hw _ hg) (by simp)),
    ← hK,hk js [] (by simp [hK]) hg (by simp),PMF.pure_bind,List.nil_append]
  apply fin_run _ _ _ _ _ ha (by simp [hK])
  intro y hy;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy;exact ho _ (hg _ hz)

def stepCost (w N : ℕ) := KM*(N+4*(8*(N+1)+2)+
  (2*(2*w+1)+1+(8*(w+1)+4)+(4*(5*(N+1)+2)+1))+2)^2

theorem cost (G : Machine) (l w K : ℕ) :
    let N := cap l w K
    (machine G l w K).cost ≤ KL*(N+K+stepCost w N+LamportMap.finCost N+1)^8*G.cost^6 := by
  let N := cap l w K
  have h : (stepM w N).cost ≤ stepCost w N := by
    apply (cost_parseM_le _ (lf ..) _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [stepCost,step,LamportMap.fields,LamportMap.nextP,Prog.nop,pcount,pcount_rdN,pcount_frmL,pcount_mvL];omega
  apply (MLoop.cost_loopMachine_le_pow ..).trans
  apply Nat.mul_le_mul_right
  apply (loopC_le ..).trans
  gcongr
  exact LamportMap.fin_cost N

theorem det (G : Machine) (hd : G.Deterministic) (l w K : ℕ) : (machine G l w K).Deterministic := by
  apply MLoop.deterministic_loopMachine _ _ _ hd
  · exact LamportEntryU.det_parse _ _ _ _ (cf ..)
  · exact LamportEntryU.det_parse _ _ _ _ (cf_frmL ..)


abbrev Item := ℕ × List Bool

def job (pw : List Bool) (i : Item) := WinternitzChainU.st pw i.1 i.2
def value (f : List Bool → List Bool) (i : Item) := f^[i.1] i.2
def width (pw : List Bool) (n d : ℕ) := WinternitzChainU.cap pw n d

noncomputable def chains (p : Params) (k l K : ℕ) (G : Machine) :=
  let pw := owPw p k
  machine (WinternitzChainU.machine G pw p.len p.iters) l (width pw p.len p.iters) K

theorem chains_run (p : Params) (k l K : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len)
    (a : List Bool) (js : List Item) (ha : a.length≤l) (hK : js.length=K)
    (hg : ∀ z∈js,z.1≤p.iters ∧ z.2.length=p.len) :
    (chains p k l K (g.machine IterOneWay.Alg.eval)).run (state a (js.map (job (owPw p k))) []) =
      PMF.pure (encodeTuple [a,encodeTuple (js.map (value f))]) := by
  apply run_jobs _ _ _ (fun z => z.1≤p.iters ∧ z.2.length=p.len) _ _ _ _ _ ha hK hg
  · intro z hz;exact WinternitzChainU.length_st _ _ _ _ _ hz.1 hz.2
  · intro z hz;rw [value,iterate_len hfl z.1 _ hz.2];simp [width,WinternitzChainU.cap];omega
  · intro z hz;exact WinternitzChainU.machine_run p k g f hf hfl hn _ hz.1 _ hz.2

end Foundations.WinternitzBatch

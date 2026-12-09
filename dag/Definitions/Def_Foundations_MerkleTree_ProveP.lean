import Definitions.Def_Foundations_MerkleTree_PathRead

/-! # Polynomial Merkle authentication-path finalizer
The unary leaf index dispatches to at most one program per leaf. Each branch
reads at most depth sibling frames from the post-order transcript and emits the
authentication path. The program size is polynomial in the number of leaves.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTS MTL MTQ MTI GGMHM GlueP ElGamalM
open MerkleDamgard.MDL

def choosePos (Q : ℕ → Prog 42) : ℕ → ℕ → Prog 42
  | _,0 => nop 9
  | b,n+1 => .ifBlank 1 (Q b) (.prim (.tail 1) ⨾ choosePos Q (b+1) n)

theorem run_choosePos (Q : ℕ → Prog 42) (b n : ℕ) (s : Store 42) (h : (s 1).length < n) :
    run (choosePos Q b n) s = run (Q (b+(s 1).length)) (Function.update s 1 []) := by
  induction n generalizing b s with
  | zero => omega
  | succ n ih =>
    rw [choosePos,run_ifBlank]
    cases e : s 1 with
    | nil => simp [← e,Function.update_eq_self]; simp [e]
    | cons a u =>
      simp only [List.cons_ne_nil,if_false,run_seq,run_prim,Prim.apply]
      rw [ih _ _ (by simp [e] at h ⊢; omega)]
      simp [e,Function.update_idem,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def branchP (d N n j : ℕ) := extractFrames n (slots d j N)
def coreP (d N n : ℕ) : Prog 42 :=
  .prim (.tail 1) ⨾ choosePos (branchP d N n) 0 (2^d) ⨾ frmN 41 9 (d*(2*n+1))
noncomputable def finPMP (d N n : ℕ) := parseM [1,2,3,4] (coreP d N n) (n+1) n

theorem lf_skipFrames (n j : ℕ) : (skipFrames n j).LoopFree := by
  induction j with | zero => trivial | succ j ih => exact ⟨lf_rdN ..,trivial,ih⟩
theorem cf_skipFrames (n j : ℕ) : (skipFrames n j).CoinFree := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := cf_rdN (11 : Fin 42) 10 39 (n+1)
    simp only [Prog.CoinFree] at *; simp [skipFrames,Prog.coinFreeB,h,ih]
theorem pc_skipFrames (n j : ℕ) : (skipFrames n j).pcount = 1+j*(8*(n+1)+3) := by
  induction j with
  | zero => simp [skipFrames,nop,pcount]
  | succ j ih => simp only [skipFrames,pcount,pcount_rdN,ih,Nat.succ_mul]; omega

theorem lf_readAt (n j : ℕ) : (readAt n j).LoopFree :=
  ⟨trivial,lf_skipFrames ..,lf_rdN ..,lf_frmN ..,trivial⟩
theorem cf_readAt (n j : ℕ) : (readAt n j).CoinFree := by
  have h := cf_skipFrames n j
  have hr := cf_rdN (11 : Fin 42) 10 39 (n+1)
  have hf := cf_frmN (9 : Fin 42) 11 n
  simp only [Prog.CoinFree] at *; simp [readAt,Prog.coinFreeB,h,hr,hf]
def readCost (n N : ℕ) := 20*(n+1)+(N+1)*(8*(n+1)+3)
theorem pc_readAt (n j N : ℕ) (hj : j ≤ N) : (readAt n j).pcount ≤ readCost n N := by
  have := Nat.mul_le_mul_right (8*(n+1)+3) hj
  simp only [readAt,pcount,pc_skipFrames,pcount_rdN,pcount_frmN,readCost]; nlinarith

theorem lf_extractFrames (n : ℕ) (is : List (Option ℕ)) : (extractFrames n is).LoopFree := by
  induction is with
  | nil => trivial
  | cons v is ih => cases v with | none => exact ⟨trivial,ih⟩ | some j => exact ⟨lf_readAt ..,ih⟩
theorem cf_extractFrames (n : ℕ) (is : List (Option ℕ)) : (extractFrames n is).CoinFree := by
  induction is with
  | nil => rfl
  | cons v is ih =>
    cases v with
    | none => simpa [extractFrames,Prog.CoinFree,Prog.coinFreeB] using ih
    | some j =>
      have h := cf_readAt n j
      simp only [Prog.CoinFree] at *; simp [extractFrames,Prog.coinFreeB,h,ih]
theorem pc_extractFrames (n N : ℕ) (is : List (Option ℕ)) (h : ∀ j, some j ∈ is → j < N) :
    (extractFrames n is).pcount ≤ 1+is.length*readCost n N := by
  induction is with
  | nil => simp [extractFrames,nop,pcount]
  | cons v is ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases v with
    | none =>
      have hh : 1 ≤ readCost n N := by unfold readCost; omega
      simp only [extractFrames,pcount,List.length_cons,Nat.succ_mul]; omega
    | some j =>
      have hh := pc_readAt n j N (h j (by simp)).le
      simp only [extractFrames,pcount,List.length_cons,Nat.succ_mul]; omega

theorem lf_choosePos {Q : ℕ → Prog 42} (h : ∀ j, (Q j).LoopFree) (n b : ℕ) :
    (choosePos Q b n).LoopFree := by
  induction n generalizing b with | zero => trivial | succ n ih => exact ⟨h _,trivial,ih _⟩
theorem cf_choosePos {Q : ℕ → Prog 42} (h : ∀ j, (Q j).CoinFree) (n b : ℕ) :
    (choosePos Q b n).CoinFree := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [Prog.CoinFree] at *; simp [choosePos,Prog.coinFreeB,h,ih]
theorem pc_choosePos {Q : ℕ → Prog 42} {C : ℕ} (h : ∀ j, (Q j).pcount ≤ C) (n b : ℕ) :
    (choosePos Q b n).pcount ≤ 1+n*(C+2) := by
  induction n generalizing b with
  | zero => simp [choosePos,nop,pcount]
  | succ n ih =>
    have := ih (b+1); have := h b
    simp only [choosePos,pcount,Nat.succ_mul]; omega

theorem lf_coreP (d N n : ℕ) : (coreP d N n).LoopFree :=
  ⟨trivial,lf_choosePos (fun _ => lf_extractFrames ..) ..,lf_frmN ..⟩
theorem cf_coreP (d N n : ℕ) : (coreP d N n).CoinFree := by
  have hc := cf_choosePos (Q := branchP d N n) (fun _ => cf_extractFrames ..) (2^d) 0
  have hf := cf_frmN (41 : Fin 42) 9 (d*(2*n+1))
  simp only [Prog.CoinFree] at *; simp [coreP,Prog.coinFreeB,hc,hf]

theorem cost_finPMP (d N n : ℕ) :
    (finPMP d N n).cost ≤ KM*(40*(n+1)+2^d*(3+d*readCost n N)+5*(d*(2*n+1))+15)^2 := by
  have hb j : (branchP d N n j).pcount ≤ 1+d*readCost n N := by
    simpa [branchP,slots,selectPath_length] using pc_extractFrames n N (slots d j N) (slots_lt d j N)
  have hc := pc_choosePos hb (2^d) 0
  apply (cost_parseM_le [1,2,3,4] (lf_coreP d N n) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp only [List.length_cons,List.length_nil,coreP,pcount,pcount_frmN]
  nlinarith

theorem word_le_tuple {w : List Bool} {ws : List (List Bool)} (h : w ∈ ws) : w.length ≤ (encodeTuple ws).length := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rw [encodeTuple_cons,List.length_append,Prog.length_frame]
    rcases h with rfl|h; omega
    exact (ih h).trans (Nat.le_add_left _ _)

theorem run_finPMP (d n i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2^d) (st ri : List Bool) (row : List (List Bool))
    (hn : (encodeTuple [unary i,st,ri,encodeTuple row]).length ≤ n) :
    (finPMP d row.length n).run (encodeTuple [unary i,st,ri,encodeTuple row]) =
    PMF.pure (encodeTuple [encodeTuple (pathPO d (i-1) row)]) := by
  let S := ld ([1,2,3,4] : List (Fin 42)) [unary i,st,ri,encodeTuple row]
  have hraw : (encodeTuple row).length ≤ n := (word_le_tuple (w := encodeTuple row) (by simp)).trans hn
  have hw w (h : w ∈ row) : w.length ≤ n := (word_le_tuple h).trans hraw
  rw [finPMP,run_parseM _ (by unfold Reserved; decide) _ (lf_coreP ..) (cf_coreP ..) _ _ _ rfl
    (fun x hx => by have hh := (word_le_tuple hx).trans hn; omega) hn]
  congr 1
  change run (coreP d row.length n) S 41 = _
  let U := Function.update S (1 : Fin 42) ((S 1).tail)
  have h1 : (U 1).length = i-1 := by simp [U,S,ld,updApp,Function.update_apply,unary]
  let V := Function.update U (1 : Fin 42) []
  rw [coreP,run_seq,run_prim]; change run _ U 41 = _
  rw [run_seq,run_choosePos _ _ _ _ (by omega),h1,Nat.zero_add]
  change run (frmN 41 9 _) (run (extractFrames n _) V) 41 = _
  rw [run_extractFrames n row hw _ (slots_lt d (i-1) row.length) V
    (by simp [V,U,S,ld,updApp,Function.update_apply]) (by rfl) (by rfl) (by rfl),slots_law]
  have hl : (encodeTuple (pathPO d (i-1) row)).length ≤ d*(2*n+1) := by
    rw [← selectPath_words]
    apply (length_encodeTuple_le n _ (selectPath_all [] _ (by simp) d (i-1) row hw)).trans
    rw [selectPath_length]
  rw [run_frmN (o := 41) (a := 9) (by decide) _ _ (by simpa [V,U,S,ld,updApp,Function.update_apply] using hl)]
  simp [V,U,S,ld,updApp,Function.update_apply,encodeTuple_single]

noncomputable def pMP (q : Params) (k secBits : ℕ) (Mh : Machine) (T : ℕ) : Machine :=
  (prepPM q secBits T).andThenLin ((loopI q k Mh T (2^q.depth)).andThenLin
    (finPMP q.depth (nT q) (outB (2^q.depth) (wmQ q) (nT q))))

theorem deterministic_pMP (q : Params) (k secBits : ℕ) (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (pMP q k secBits Mh T).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (XProg.deterministic_toMachineT _ (coinFree_progP _) _ _ _)
  apply Carry.deterministic_andThenLin _ _ (deterministic_loopM _ hMh _ _ _ _ _)
  let n := outB (2^q.depth) (wmQ q) (nT q)
  apply Kit.deterministic_machineC (.prog (parseP [1,2,3,4] (coreP q.depth (nT q) n) (n+1)))
  change (parseP [1,2,3,4] (coreP q.depth (nT q) n) (n+1)).CoinFree
  have h := cf_coreP q.depth (nT q) n
  have h' := cf_rdL (0 : Fin 42) 39 (n+1) [1,2,3,4]
  simp only [Prog.CoinFree] at *; simp [parseP,Prog.coinFreeB,h,h']

variable (q : Params) (k secBits : ℕ)
variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (Tt : ℕ)
  (hF : ∀ z, okL q.itemLen q.digestLen z = true →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, z])).support, w = MultiTapeTM.frame (F z))
  (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length = q.digestLen)
  (hl : l.length ≤ Tt)
  (T : List (List Bool)) (hT : T.length = 2 ^ q.depth) (hTx : ∀ x ∈ T, x.length = q.itemLen)

include hF hFl hl hT hTx in
/-- **The law of `P`**: the Merkle proof of leaf `i`. -/
theorem run_pMP (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ q.depth) (x : List Bool)
    (hx : x.length ≤ q.itemLen) :
    (pMP q k secBits Mh Tt).run (encodeTuple [adsPw q secBits, l, unary i, x, encodeTuple T]) =
      PMF.pure (encodeTuple [encodeTuple (path F q.depth T (i - 1))]) := by
  have h1 := length_encT_le q T hT hTx
  have hu : (unary i).length = i := by simp [unary]
  obtain ⟨hr, ho⟩ := run_loopI q k Mh F l Tt hF hFl hl T hT hTx (2 ^ q.depth) (unary i)
    (by rw [hu]; exact hi2)
  rw [pMP, Machine.run_andThenLin, prepPM, run_toMachineT_pure (wf_progP _) (coinFree_progP _) _ _
    (by simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append,
      Prog.length_frame, List.length_nil, nPP, hu]; omega), run_progP, x0W_eq', PMF.pure_bind,
    Machine.run_andThenLin, hr, PMF.pure_bind]
  have hp := run_finPMP _ _ _ hi1 hi2 _ _ _ ho
  rw [length_PO,← length_opsT,pathPO_PO] at hp
  exact hp

end Foundations.MerkleTree.MTP

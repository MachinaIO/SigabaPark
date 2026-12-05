import Definitions.Def_Foundations_CRHF
import Definitions.Def_Foundations_DH_Machines
import SigabaNeoStd.Machines.Compose.LinCost
import SigabaNeoStd.Machines.Prog.LoadB

/-!
# The concatenation combiner for collision resistance

Boneh–Shoup, Exercise 8.2(a), p. 348. Both component families are indexed by
the same uniformly sampled public parameter. The two hashes may use disjoint
parts of this parameter for independent keys. A collision of the pair is a
collision for either component, even when the functions are correlated.
Component routines append a frame body, preserve the input, and may use scratch
tapes. The composite runs them in sequence and appends one frame terminator.
Messages and public parameters have fixed widths. Widths may differ between
the two digest spaces. All clocks and reduction factors are explicit.
-/

namespace Foundations.CRCombiner
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open NumberKit DHM
open scoped Prog ENNReal

def params (sec L d : ℕ) : CRHash.Params := ⟨sec,{L},d⟩

def header (sec L d : ℕ) := MultiTapeTM.frame (CRHash.paramsWord (params sec L d))

/-- A component with input on tape zero and append-only output on tape one.
The component's PB certificate bounds its elementary tape operations. -/
structure Component (a key L d : ℕ) where
  digest : List Bool → List Bool → List Bool
  prog : Prog (a+2)
  steps : ℕ
  bounded : PB prog steps
  wf : prog.WF
  deterministic : prog.CoinFree
  width (r m : List Bool) : r.length = key → m.length = L → (digest r m).length = d
  computes (r m : List Bool) (s : Store (a+2)) : r.length = key → m.length = L →
    s 0 = encodeTuple [r,m] →
    run prog s 0 = s 0 ∧ run prog s 1 = s 1 ++ frameBody (digest r m)

variable {a key L d e : ℕ}

def pair (F : Component a key L d) (G : Component a key L e) : Component a key L (d+e) where
  digest r m := F.digest r m ++ G.digest r m
  prog := F.prog ⨾ G.prog
  steps := F.steps + G.steps
  bounded := F.bounded.seq G.bounded
  wf := ⟨F.wf,G.wf⟩
  deterministic := by
    simpa [Prog.CoinFree,Prog.coinFreeB] using And.intro F.deterministic G.deterministic
  width r m hr hm := by simp [F.width r m hr hm,G.width r m hr hm]
  computes r m s hr hm h0 := by
    obtain ⟨hf0,hf1⟩ := F.computes r m s hr hm h0
    obtain ⟨hg0,hg1⟩ := G.computes r m _ hr hm (hf0.trans h0)
    exact ⟨hg0.trans hf0,by simpa [run_seq,hf1,frameBody,List.append_assoc] using hg1⟩

/-- A clocked setup program, independent of the text of the parameters. -/
def setupProg (k : ℕ) : Prog 4 :=
  coinsP 2 3 k ⨾ frameMoveN 1 2 k ⨾ .prim (.snoc 1 false)

noncomputable def setupM (k : ℕ) := (XProg.prog (setupProg k)).toMachineB 0 1 0

theorem setup_run (k : ℕ) (x : List Bool) :
    (setupM k).run x = (uniformWord k).map (fun r => encodeTuple [r]) := by
  have hw : (setupProg k).WF := ⟨wf_coinsP _ _ _,wf_frameMoveN _ _ _,trivial⟩
  rw [setupM,XProg.run_toMachineB (.prog (setupProg k)) hw]
  let s := inputStore (0 : Fin 4) (x.take (0+1))
  change ((Prog.law (setupProg k) s).map (fun u => u 1)) = _
  have hc : (frameMoveN (1 : Fin 4) 2 k ⨾ .prim (.snoc 1 false)).CoinFree := by
    simpa [Prog.CoinFree,Prog.coinFreeB] using coinFree_frameMoveN (1 : Fin 4) 2 k
  rw [setupProg,Prog.law_seq,law_coinsP (by decide) k s (by simp [s,inputStore]), PMF.bind_map]
  simp only [Function.comp_def, Prog.law_eq_run_of_coinFree _ hc, PMF.map_bind, PMF.pure_map]
  change ((uniformWord k).bind _) = _
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro u hu
  have hlen := BitString.length_of_mem_support_uniformList hu
  simp [run_seq,run_frameMoveN (by decide : (1 : Fin 4) ≠ 2),s,inputStore,hlen,
    run_prim,Prim.apply,Prog.encodeTuple_single,frame_eq,List.take_of_length_le hlen.le]

def hashProg (F : Component a key L d) (sec : ℕ) :=
  dropN (0 : Fin (a+2)) (header sec L d).length ⨾ F.prog ⨾ .prim (.snoc 1 false)

def hashSteps (F : Component a key L d) (sec : ℕ) :=
  ((header sec L d).length + 1) + (F.steps+1)

def hashLen (sec key L d : ℕ) := (header sec L d).length + (2*key+1) + (2*L+1)

noncomputable def hashM (F : Component a key L d) (sec : ℕ) :=
  progMachine (hashProg F sec) (hashLen sec key L d) (hashSteps F sec)

theorem hash_cf (F : Component a key L d) (sec : ℕ) : (hashProg F sec).CoinFree := by
  have h := coinFree_dropN (0 : Fin (a+2)) (header sec L d).length
  simpa [hashProg,Prog.CoinFree,Prog.coinFreeB] using And.intro h F.deterministic

theorem hash_run (F : Component a key L d) (sec : ℕ) (r m : List Bool)
    (hr : r.length = key) (hm : m.length = L) : (hashM F sec).run
    (encodeTuple [CRHash.paramsWord (params sec L d),r,m]) = PMF.pure (encodeTuple [F.digest r m]) := by
  let s := inputStore (0 : Fin (a+2)) (encodeTuple [CRHash.paramsWord (params sec L d),r,m])
  have h0 : (s 0).drop (header sec L d).length = encodeTuple [r,m] := by
    change ((header sec L d) ++ encodeTuple [r,m]).drop _ = _
    rw [List.drop_left]
  have h10 : (1 : Fin (a+2)) ≠ 0 := by simp
  have out := (F.computes r m (Function.update s 0 (encodeTuple [r,m])) hr hm (by simp)).2
  have hw : (hashProg F sec).WF := ⟨wf_dropN _ _,F.wf,trivial⟩
  have hb : PB (hashProg F sec) (hashSteps F sec) :=
    (pb_dropN _ _).seq (F.bounded.seq (pb_prim _))
  apply Eq.trans (run_progMachine _ hw (hash_cf F sec) hb _ ?_)
  · change PMF.pure (run (hashProg F sec) s 1) = _
    rw [hashProg, run_seq,run_dropN,h0, run_seq,run_prim]
    change PMF.pure (F.prog.run (Function.update s 0 (encodeTuple [r,m])) 1 ++ [false]) = _
    rw [out]
    simp [s,inputStore,h10,Prog.encodeTuple_single,frame_eq]
  · change ((header sec L d) ++ encodeTuple [r,m]).length ≤ _
    simp [hashLen,Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame,hr,hm]
    omega

noncomputable def impl (F : Component a key L d) (sec : ℕ) : Impl CRHash.sig where
  machine i := if i = CRHash.Alg.setup then setupM key else hashM F sec
  deterministic i hi := by
    split
    · rename_i h
      subst i
      contradiction
    · exact deterministic_progMachine _ (hash_cf F sec) _ _

theorem setup_law (F : Component a key L d) (sec : ℕ) :
    CRHash.setup (params sec L d) (impl F sec) = uniformWord key := by
  simp only [CRHash.setup,out1,Impl.run,impl,ite_true,setup_run,PMF.map_comp]
  conv_rhs => rw [← PMF.map_id (uniformWord key)]
  congr 1
  funext r
  change (decodeTuple 1 (encodeTuple [r])).getD 0 [] = r
  rw [show 1 = [r].length by rfl,decodeTuple_encodeTuple]
  rfl

theorem hash_law (F : Component a key L d) (sec : ℕ) (r m : List Bool)
    (hr : r.length = key) (hm : m.length = L) :
    CRHash.hash (params sec L d) (impl F sec) r m = PMF.pure (F.digest r m) :=
  DHImpl.out1_of_run _ _ _ _ _ rfl (hash_run F sec r m hr hm)

theorem wellDefined (F : Component a key L d) (sec : ℕ) :
    CRHash.WellDefined (params sec L d) (impl F sec) := by
  intro r m hr hm
  rw [setup_law] at hr
  have hl := BitString.length_of_mem_support_uniformList hr
  have hL : m.length = L := by simpa [CRHash.IsMsg,HasLen,params] using hm
  rw [hash_law F sec r m hl hL,prob,PMF.toOuterMeasure_pure_apply]
  simp [params,F.width r m hl hL]

/-- Change the parameters shown to the finder, preserving the framed public seed. -/
def preProg (fromW toW : List Bool) (k : ℕ) : Prog 2 :=
  dropN 0 fromW.length ⨾ emitW 1 toW ⨾ moveN 1 0 (2*k+1)

def preSteps (fromW toW : List Bool) (k : ℕ) :=
  (fromW.length+1) + ((toW.length+1) + (2*(2*k+1)+1))

noncomputable def pre (fromW toW : List Bool) (k : ℕ) : Machine :=
  progMachine (preProg fromW toW k) (fromW.length + (2*k+1)) (preSteps fromW toW k)

theorem pre_run (f t r : List Bool) (hr : r.length = key) :
    (pre f t key).run (f ++ MultiTapeTM.frame r) = PMF.pure (t ++ MultiTapeTM.frame r) := by
  have hb : PB (preProg f t key) (preSteps f t key) :=
    (pb_dropN _ _).seq ((pb_emitW _ _).seq (pb_moveN _ _ _))
  have wf : (preProg f t key).WF := ⟨wf_dropN _ _,wf_emitW _ _,wf_moveN _ _ _⟩
  have cf : (preProg f t key).CoinFree := by
    simpa [preProg,Prog.CoinFree,Prog.coinFreeB] using
      And.intro (coinFree_dropN (0 : Fin 2) f.length)
        ⟨coinFree_emitW (1 : Fin 2) t,coinFree_moveN (1 : Fin 2) 0 (2*key+1)⟩
  rw [pre,run_progMachine _ wf cf hb _ (by simp [Prog.length_frame,hr])]
  simp [preProg,run_seq,run_dropN,run_emitW,run_moveN (by decide : (1 : Fin 2) ≠ 0),
    inputStore, List.drop_left, List.take_of_length_le (show (MultiTapeTM.frame r).length ≤
      2*key+1 by simp [Prog.length_frame,hr])]

def factor (f t : List Bool) (k : ℕ) :=
  let N := preSteps f t k
  let S := 60*N+4
  500000 * (progClock (f.length+(2*k+1)) N + 6*S*3^2*(12+S))

theorem pre_cost (f t : List Bool) (k : ℕ) :
    500000 * (pre f t k).cost ≤ factor f t k := by
  have lfMove (u v : Fin 2) (j : ℕ) : (moveN u v j).LoopFree := by
    induction j with
    | zero => trivial
    | succ j ih => exact ⟨trivial,trivial,ih⟩
  have countMove (u v : Fin 2) (j : ℕ) : pcount (moveN u v j) = 2*j+1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [moveN,pcount,ih]; ring
  have lf : (preProg f t k).LoopFree :=
    ⟨lf_dropN _ _,lf_emitW _ _,lfMove _ _ _⟩
  have hs := size_le_of_loopFree lf
  have hc : pcount (preProg f t k) = preSteps f t k := by
    simp [preProg,pcount,DHM.pcount_dropN,pcount_emitW,countMove,preSteps]
  rw [hc] at hs
  have ht : Nat.size ((preProg f t k).size+4) ≤ (preProg f t k).size+4 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  rw [pre,cost_progMachine]
  simp only [factor,Machine.entryBits,Nat.size_zero,Nat.mul_zero,Nat.add_zero,pow_zero,mul_one]
  gcongr <;> omega

/-- A projected collision law. Its proof uses only implication between the component equalities. -/
theorem projected (F : Component a key L d) (J : Component a key L e)
    (src tgt : ℕ) (A : Machine)
    (hf : ∀ r m m', r.length = key → m.length = L → m'.length = L →
      J.digest r m = J.digest r m' → F.digest r m = F.digest r m') :
    prob (CRHash.crExp (params tgt L e) (impl J tgt) A) (· = true) ≤
    prob (CRHash.crExp (params src L d) (impl F src)
      ((pre (header src L d) (header tgt L e) key).andThenLin A)) (· = true) := by
  unfold prob
  apply ENNReal.toReal_mono (by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))
  simp only [CRHash.crExp,setup_law,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro r
  by_cases hr : r ∈ (uniformWord key).support
  · have hl := BitString.length_of_mem_support_uniformList hr
    have hp : (pre (header src L d) (header tgt L e) key).run
        (encodeTuple [CRHash.paramsWord (params src L d),r]) =
        PMF.pure (encodeTuple [CRHash.paramsWord (params tgt L e),r]) := by
      simpa only [Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_nil,header] using
        pre_run (header src L d) (header tgt L e) r hl
    dsimp only
    rw [Machine.run_andThenLin,hp,PMF.pure_bind]
    apply mul_le_mul_right
    apply tsum_le_tsum
    intro out
    apply mul_le_mul_right
    split
    · rename_i u v hdec
      unfold CRHash.isCollision
      have hm (t l : ℕ) (w : List Bool) : CRHash.IsMsg (params t L l) w ↔ w.length = L := by
        simp [CRHash.IsMsg,HasLen,params]
      simp only [hm]
      split
      · rename_i h
        simp only [hash_law _ _ _ _ hl h.1, hash_law _ _ _ _ hl h.2.1, PMF.pure_bind,
          PMF.pure_map,PMF.toOuterMeasure_pure_apply,Set.mem_setOf_eq,decide_eq_true_eq]
        by_cases he : J.digest r u = J.digest r v
        · simp [he,hf r u v hl h.1 h.2.1 he]
        · simp [he]
      · exact le_rfl
    · exact le_rfl
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]

theorem secure_of_projection (F : Component a key L d) (J : Component a key L e)
    (src tgt : ℕ) (hF : CRHash.CollisionResistant (params src L d) (impl F src))
    (hf : ∀ r m m', r.length = key → m.length = L → m'.length = L →
      J.digest r m = J.digest r m' → F.digest r m = F.digest r m')
    (hb : 2^tgt * factor (header src L d) (header tgt L e) key ≤ 2^src) :
    CRHash.CollisionResistant (params tgt L e) (impl J tgt) := by
  intro A
  let f := header src L d
  let t := header tgt L e
  let B := (pre f t key).andThenLin A
  let P := prob (CRHash.crExp (params src L d) (impl F src) B) (· = true)
  let Q := prob (CRHash.crExp (params tgt L e) (impl J tgt) A) (· = true)
  have hq : Q ≤ P := projected F J src tgt A hf
  have hp : 0 ≤ P := ENNReal.toReal_nonneg
  have h₁ : (2:ℝ)^src * P ≤ B.cost := hF B
  have h₂ : (B.cost : ℝ) ≤ (factor f t key : ℝ) * A.cost := by
    exact_mod_cast ((pre f t key).cost_andThenLin_le_mul A).trans
      (Nat.mul_le_mul_right _ (pre_cost f t key))
  have h₃ : (2:ℝ)^tgt * factor f t key ≤ 2^src := by exact_mod_cast hb
  have pos : 0 < (factor f t key : ℝ) := by unfold factor progClock; positivity
  change (2:ℝ)^tgt * Q ≤ A.cost
  apply le_of_mul_le_mul_left (a := (factor f t key : ℝ)) _ pos
  calc
    _ ≤ ((2:ℝ)^tgt * factor f t key) * P := by
      calc
        _ ≤ (factor f t key : ℝ) * (2^tgt * P) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hq (by positivity)) pos.le
        _ = _ := by ring
    _ ≤ (2:ℝ)^src * P := mul_le_mul_of_nonneg_right h₃ hp
    _ ≤ _ := h₁.trans h₂


/-- Cost of setup, using the primitive count of the fair-coin sampler and framer. -/
def setupBound (k : ℕ) :=
  let N := 6*k+3
  let S := 60*N+5
  progClock 1 N + 6*S*3^4*(20+S)

private theorem samplerCost (P : Prog 4) (lf : P.LoopFree) (N : ℕ) (hN : pcount P = N) :
    ((XProg.prog P).toMachineB 0 1 0).cost ≤
      progClock 1 N + 6*(60*N+5)*3^4*(20+(60*N+5)) := by
  let ℓ := Prog.inputBound (0 : Fin 4) 1
  have hl : ∀ i, ℓ i ≤ 1 := by intro i; by_cases h : i = 0 <;> simp [ℓ,Prog.inputBound,h]
  have ht := timeBoundT_le_pcount P lf ℓ hl
  have hb : lenBoundT P ℓ (1 : Fin 4) ≤ 1 + pcount P := ((lenBoundT_mono P hl 1).trans (lenBoundT_const_le P _ 1)).trans
    (lenBound_le_pcount P lf 1)
  have hs := size_le_of_loopFree lf
  rw [hN] at ht hb hs
  have hz : Nat.size (P.size+5) ≤ P.size+5 := Nat.size_le.mpr Nat.lt_two_pow_self
  apply Nat.add_le_add
  · change 4 + timeBoundT P ℓ + (2*lenBoundT P ℓ 1+2) ≤ progClock 1 N
    unfold progClock primTime
    have hr : N*(2*(1+N)+5) = N*(2*1+2*N+5) := by ring
    rw [hr] at ht
    omega
  · rw [XProg.descLen_toMachineB,XProg.card_state]
    simp only [XProg.size,pow_zero,mul_one,Machine.entryBits,Nat.size_zero,Nat.mul_zero,Nat.add_zero]
    change 6*(P.size+5)*3^4*(20+Nat.size (P.size+5)) ≤ _
    gcongr <;> omega

theorem setup_cost (k : ℕ) : (setupM k).cost ≤ setupBound k := by
  apply samplerCost (setupProg k) ⟨lf_coinsP _ _ _,lf_frameMoveN _ _ _,trivial⟩
  simp [setupProg,pcount,pcount_coinsP,pcount_frameMoveN]
  ring

def hashBound (F : Component a key L d) (sec : ℕ) :=
  let S := 36*(header sec L d).length + 36 + F.prog.size + 60 + 4
  progClock (hashLen sec key L d) (hashSteps F sec) +
    6*S*3^(a+2)*(4+4*(a+2)+S)

theorem hash_cost (F : Component a key L d) (sec : ℕ) : (hashM F sec).cost ≤ hashBound F sec := by
  have hs : (hashProg F sec).size = 36*(header sec L d).length+36+F.prog.size+60 := by
    simp [hashProg,Prog.size,NumberKit.size_dropN,Prim.pad]
    omega
  rw [hashM,cost_progMachine,hs]
  simp only [hashBound,Machine.entryBits,pow_zero,mul_one,Nat.mul_zero,Nat.add_zero,Nat.size_zero]
  gcongr
  exact Nat.size_le.mpr Nat.lt_two_pow_self

noncomputable def submission (F : Component a key L d) (sec : ℕ) (R : Registry) :
    Submission (CRHash (params sec L d)) R where
  impl := impl F sec
  deps _ := []
  N := setupBound key + hashBound F sec

theorem cost_le (F : Component a key L d) (sec : ℕ) :
    CRHash.cost (impl F sec) ≤ setupBound key + hashBound F sec := by
  have ht : CRHash.cost (impl F sec) = (setupM key).cost + (hashM F sec).cost := by
    change _ + _ + (_ + _) = _ + _
    simp [CRHash.cost,impl,CRHash.Alg.hash,CRHash.Alg.setup,Machine.cost]
    omega
  rw [ht]
  exact Nat.add_le_add (setup_cost key) (hash_cost F sec)

theorem pair_left (F : Component a key L d) (G : Component a key L e)
    (r u v : List Bool) (hr : r.length = key) (hu : u.length = L) (hv : v.length = L)
    (heq : (pair F G).digest r u = (pair F G).digest r v) : F.digest r u = F.digest r v := by
  exact List.append_inj_left heq ((F.width r u hr hu).trans (F.width r v hr hv).symm)

theorem pair_right (F : Component a key L d) (G : Component a key L e)
    (r u v : List Bool) (hr : r.length = key) (hu : u.length = L) (hv : v.length = L)
    (heq : (pair F G).digest r u = (pair F G).digest r v) : G.digest r u = G.digest r v := by
  exact List.append_inj_right heq ((F.width r u hr hu).trans (F.width r v hr hv).symm)

end Foundations.CRCombiner

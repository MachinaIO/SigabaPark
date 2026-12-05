import Definitions.Def_Foundations_RSATDF_GenLayout

/-!
# The RSA key generator machine: static bounds of the framed pieces

`HX p A A' t` (`Def_Foundations_RSATDF_GenLayout`): from every per-tape bound below the main
vector `A` (blank regions), the framed program `p` ends below the main vector `A'` (blank regions)
within time `t`. Rules:

* `HX_seq`, `HX_mono`;
* `HX_M`: a main program, by its own per-tape bounds; `timeT_lf`: a loop-free program costs at
  most `pcount (2 (B + pcount) + 5)` from bounds at most `B`;
* `HX_callP`, `HX_callQ`: a call costs the called program's time bound at the length `L` at which
  it is known, as soon as the input registers are below `L` (whatever the other registers);
* `HX_loop`: a loop whose body keeps the vector `A` costs `A CT` rounds.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem embedF_of_not_mem {k m : ℕ} {α : Type} (e : Fin m ↪ Fin k) (f : Fin k → α)
    (g : Fin m → α) {l : Fin k} (h : ∀ j, e j ≠ l) : embedF e f g l = f l := by
  rcases embedF_cases e f g l with ⟨_, h'⟩ | ⟨j, hj, _⟩
  · exact h'
  · exact absurd hj (h j)

theorem supB_le_of {k : ℕ} {ℓ : Fin k → ℕ} {B : ℕ} (h : ∀ i, ℓ i ≤ B) : supB ℓ ≤ B :=
  Finset.sup_le fun i _ => h i

/-- **A loop-free program** costs at most `pcount (2 (B + pcount) + 5)` from bounds at most `B`. -/
theorem timeT_lf {k : ℕ} (p : Prog k) (hp : p.LoopFree) {B : ℕ} {a : Fin k → ℕ}
    (ha : ∀ i, a i ≤ B) : Prog.timeBoundT p a ≤ pcount p * (2 * (B + pcount p) + 5) :=
  ((Prog.timeBoundT_mono p (fun i => ha i)).trans (Prog.timeBoundT_const_le p B)).trans
    (timeBound_le_pcount p hp B)

namespace Cfg

variable (c : Cfg)

/-- The per-tape bound of a main vector with blank regions. -/
def vec (A : Fin NM → ℕ) : Fin c.K → ℕ := fun i => if h : i.val < NM then A ⟨i.val, h⟩ else 0

@[simp] theorem vec_eM (A : Fin NM → ℕ) (j : Fin NM) : c.vec A (c.eM j) = A j := by
  unfold vec; rw [dif_pos (show (c.eM j).val < NM from j.isLt)]; rfl
@[simp] theorem vec_eP (A : Fin NM → ℕ) (j : Fin c.kP) : c.vec A (c.eP j) = 0 := by
  unfold vec; rw [dif_neg (by rw [eP_val]; omega)]
@[simp] theorem vec_eQ (A : Fin NM → ℕ) (j : Fin c.kQ) : c.vec A (c.eQ j) = 0 := by
  unfold vec; rw [dif_neg (by rw [eQ_val]; omega)]

theorem vec_le {A : Fin NM → ℕ} {B : ℕ} (h : ∀ j, A j ≤ B) (t : Fin c.K) : c.vec A t ≤ B := by
  rcases c.tape_cases t with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [h]

theorem le_vec {ℓ : Fin c.K → ℕ} {A : Fin NM → ℕ} (hM : ∀ j, ℓ (c.eM j) ≤ A j)
    (hP : ∀ j, ℓ (c.eP j) ≤ 0) (hQ : ∀ j, ℓ (c.eQ j) ≤ 0) : ℓ ≤ c.vec A := by
  intro t
  rcases c.tape_cases t with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [vec_eM]; exact hM j
  · rw [vec_eP]; exact hP j
  · rw [vec_eQ]; exact hQ j

/-- The static-bound judgement of a framed piece. -/
def HX (p : XProg c.K) (A A' : Fin NM → ℕ) (t : ℕ) : Prop :=
  ∀ ℓ, ℓ ≤ c.vec A → XProg.lenBoundT p ℓ ≤ c.vec A' ∧ XProg.timeBoundT p ℓ ≤ t

variable {c}

theorem HX_seq {p q : XProg c.K} {A A1 A2 : Fin NM → ℕ} {t1 t2 : ℕ} (hp : c.HX p A A1 t1)
    (hq : c.HX q A1 A2 t2) : c.HX (.seq p q) A A2 (t1 + t2) := by
  intro ℓ hℓ
  obtain ⟨l1, ti1⟩ := hp ℓ hℓ
  obtain ⟨l2, ti2⟩ := hq _ l1
  exact ⟨l2, by rw [XProg.timeBoundT_seq]; omega⟩

theorem HX_mono {p : XProg c.K} {A A' B B' : Fin NM → ℕ} {t t' : ℕ} (h : c.HX p A A' t)
    (hB : B ≤ A) (hB' : A' ≤ B') (ht : t ≤ t') : c.HX p B B' t' := by
  intro ℓ hℓ
  have hv : c.vec B ≤ c.vec A := fun i => by
    unfold vec; split_ifs; exacts [hB _, le_rfl]
  have hv' : c.vec A' ≤ c.vec B' := fun i => by
    unfold vec; split_ifs; exacts [hB' _, le_rfl]
  obtain ⟨h1, h2⟩ := h ℓ (hℓ.trans hv)
  exact ⟨h1.trans hv', h2.trans ht⟩

/-- **A main program.** -/
theorem HX_M (p : Prog NM) {A A' : Fin NM → ℕ} {t : ℕ} (hlen : Prog.lenBoundT p A ≤ A')
    (ht : ∀ a, a ≤ A → Prog.timeBoundT p a ≤ t) : c.HX (c.M p) A A' t := by
  intro ℓ hℓ
  have ha : (fun j => ℓ (c.eM j)) ≤ A := fun j => by simpa using hℓ (c.eM j)
  refine ⟨fun t' => ?_, ht _ ha⟩
  show embedF c.eM ℓ (Prog.lenBoundT p (fun j => ℓ (c.eM j))) t' ≤ _
  rcases c.tape_cases t' with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [embedF_apply_self, vec_eM]
    exact (Prog.lenBoundT_mono p ha j).trans (hlen j)
  · rw [embedF_of_not_mem _ _ _ (fun j' => c.eM_ne_eP j' j)]
    simpa using hℓ (c.eP j)
  · rw [embedF_of_not_mem _ _ _ (fun j' => c.eM_ne_eQ j' j)]
    simpa using hℓ (c.eQ j)

/-- **A loop-free main program**, by its per-tape length bound and its primitive count. -/
theorem HX_M_lf (p : Prog NM) (hp : p.LoopFree) {A A' : Fin NM → ℕ} {B : ℕ}
    (hA : ∀ j, A j ≤ B) (hlen : Prog.lenBoundT p A ≤ A') :
    c.HX (c.M p) A A' (pcount p * (2 * (B + pcount p) + 5)) :=
  HX_M p hlen fun a ha => timeT_lf p hp (fun i => (ha i).trans (hA i))

/-- **A loop** whose body keeps the vector `A`: `A CT` rounds. -/
theorem HX_loop {body : XProg c.K} {A : Fin NM → ℕ} {t B : ℕ} (CT : Fin NM)
    (h : c.HX body A A t) (hA : ∀ j, A j ≤ B) :
    c.HX (.loop (c.eM CT) body) A A (A CT * (2 * B + 3 + t + 1) + 2) := by
  intro ℓ hℓ
  have hinv : XProg.loopStepT (c.eM CT) body (c.vec A) ≤ c.vec A :=
    (h _ (tailB_le _ _)).1
  refine ⟨XProg.lenBoundT_loop_le_of_inv _ body hℓ hinv, ?_⟩
  refine (XProg.timeBoundT_loop_le_of_inv _ body hℓ hinv).trans ?_
  have h1 := XProg.roundTimeT_le body (c.eM CT) (c.vec A)
  have h2 := (h (c.vec A) le_rfl).2
  have h3 : supB (c.vec A) ≤ B := supB_le_of (c.vec_le hA)
  have h4 : ℓ (c.eM CT) ≤ A CT := by simpa using hℓ (c.eM CT)
  exact Nat.add_le_add_right (Nat.mul_le_mul h4 (by omega)) 2

/-- **A call of `P`**: its time bound at `L`, once the source register is below `L`. -/
theorem HX_callP {src flag : Fin NM} {A : Fin NM → ℕ} {L B : ℕ} (hsrc : A src ≤ L)
    (hA : ∀ j, A j ≤ B) (hL : L ≤ B) (hLP : Prog.lenBound c.P L ≤ B) :
    c.HX (c.callP src flag) A (Function.update A flag (Prog.lenBound c.P L))
      ((2 * B + 3) + Prog.timeBound c.P L + (c.kP + 2) * (2 * (B + (c.kP + 2)) + 5)) := by
  intro ℓ hℓ
  have hℓB : ∀ i, ℓ i ≤ B := fun i => (hℓ i).trans (c.vec_le hA i)
  set ℓ1 := Function.update ℓ (c.eP c.i0) (ℓ (c.eM src)) with hℓ1
  have hin : ∀ j, ℓ1 (c.eP j) ≤ L := by
    intro j
    by_cases hj : j = c.i0
    · subst hj; rw [hℓ1, Function.update_self]; exact (show ℓ (c.eM src) ≤ A src by simpa using hℓ (c.eM src)).trans hsrc
    · rw [hℓ1, Function.update_of_ne (fun e => hj (c.eP.injective e))]
      have := hℓ (c.eP j); simp at this; omega
  set ℓ2 := embedF c.eP ℓ1 (fun _ => Prog.lenBound c.P L) with hℓ2
  have hl2 : XProg.lenBoundT (.frame c.eP (.prog c.P)) ℓ1 ≤ ℓ2 :=
    XProg.lenBoundT_frame_le c.eP c.P ℓ1 L hin
  have hℓ2B : ∀ i, ℓ2 i ≤ B := by
    intro i
    rw [hℓ2]
    rcases embedF_cases c.eP ℓ1 (fun _ => Prog.lenBound c.P L) i with ⟨_, h⟩ | ⟨j, _, h⟩
    · rw [h, hℓ1]
      by_cases hi : i = c.eP c.i0
      · subst hi; rw [Function.update_self]; exact hℓB _
      · rw [Function.update_of_ne hi]; exact hℓB _
    · rw [h]; exact hLP
  set tail3 : Prog c.K := .seq (.prim (.copy (c.eM flag) (c.eP c.o)))
    (clears (c.eM 0) (List.ofFn c.eP)) with htail3
  have hlf3 : tail3.LoopFree := ⟨trivial, lf_clears _ _⟩
  have hpc3 : pcount tail3 = c.kP + 2 := by
    rw [htail3]; simp only [pcount, pcount_clears, List.length_ofFn]; omega
  refine ⟨?_, ?_⟩
  · show XProg.lenBoundT (.prog tail3)
      (XProg.lenBoundT (.frame c.eP (.prog c.P)) ℓ1) ≤ _
    refine (XProg.lenBoundT_mono (.prog tail3) hl2).trans ?_
    show Prog.lenBoundT (clears (c.eM 0) (List.ofFn c.eP))
      (Prim.lenT (.copy (c.eM flag) (c.eP c.o)) ℓ2) ≤ _
    rw [lenBoundT_clears]
    intro t
    rcases c.tape_cases t with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [if_neg (c.eM_not_mem_P j), Prim.lenT, vec_eM]
      by_cases hj : j = flag
      · subst hj; simp [hℓ2]
      · rw [Function.update_of_ne (fun e => hj (c.eM.injective e)), Function.update_of_ne hj,
          hℓ2, embedF_of_not_mem _ _ _ (fun j' => c.eM_ne_eP j j' ∘ Eq.symm), hℓ1,
          Function.update_of_ne (c.eM_ne_eP j c.i0)]
        simpa using hℓ (c.eM j)
    · simp [c.eP_mem_P j]
    · simp only [if_neg (c.eQ_not_mem_P j), Prim.lenT, vec_eQ]
      rw [Function.update_of_ne (c.eM_ne_eQ flag j).symm, hℓ2,
        embedF_of_not_mem _ _ _ (fun j' => c.eP_ne_eQ j' j), hℓ1,
        Function.update_of_ne (c.eP_ne_eQ c.i0 j).symm]
      simpa using hℓ (c.eQ j)
  · show Prog.timeBoundT (.prim (.copy (c.eP c.i0) (c.eM src))) ℓ +
      (XProg.timeBoundT (.frame c.eP (.prog c.P)) ℓ1 +
        XProg.timeBoundT (.prog tail3) (XProg.lenBoundT (.frame c.eP (.prog c.P)) ℓ1)) ≤ _
    have t1 : Prog.timeBoundT (.prim (.copy (c.eP c.i0) (c.eM src))) ℓ ≤ 2 * B + 3 := by
      have := supB_le_of hℓB
      simp only [Prog.timeBoundT, Prim.pad]; omega
    have t2 := XProg.timeBoundT_frame_le c.eP c.P ℓ1 L hin
    have t3 : XProg.timeBoundT (.prog tail3) (XProg.lenBoundT (.frame c.eP (.prog c.P)) ℓ1) ≤
        (c.kP + 2) * (2 * (B + (c.kP + 2)) + 5) := by
      rw [← hpc3]
      exact timeT_lf tail3 hlf3 (fun i => (hl2 i).trans (hℓ2B i))
    omega

/-- **A call of `Q`**: its time bound at `L`, once both input registers are below `L`. -/
theorem HX_callQ {a1 a2 flag out : Fin NM} {A : Fin NM → ℕ} {L B : ℕ} (h1 : A a1 ≤ L)
    (h2 : A a2 ≤ L) (hA : ∀ j, A j ≤ B) (hL : L ≤ B) (hLQ : Prog.lenBound c.Q L ≤ B) :
    c.HX (c.callQ a1 a2 flag out) A
      (Function.update (Function.update A flag (Prog.lenBound c.Q L)) out (Prog.lenBound c.Q L))
      (2 * (2 * (B + 2) + 5) + Prog.timeBound c.Q L + (c.kQ + 3) * (2 * (B + (c.kQ + 3)) + 5)) := by
  intro ℓ hℓ
  have hℓB : ∀ i, ℓ i ≤ B := fun i => (hℓ i).trans (c.vec_le hA i)
  set head : Prog c.K := .seq (.prim (.copy (c.eQ c.i1) (c.eM a1)))
    (.prim (.copy (c.eQ c.i2) (c.eM a2))) with hhead
  set ℓ1 := Function.update (Function.update ℓ (c.eQ c.i1) (ℓ (c.eM a1))) (c.eQ c.i2)
    (ℓ (c.eM a2)) with hℓ1
  have e1 : Prog.lenBoundT head ℓ = ℓ1 := by
    simp only [hhead, Prog.lenBoundT, Prim.lenT, hℓ1]
    rw [Function.update_of_ne (c.eM_ne_eQ a2 c.i1)]
  have hin : ∀ j, ℓ1 (c.eQ j) ≤ L := by
    intro j
    rw [hℓ1]
    by_cases hj2 : j = c.i2
    · subst hj2; rw [Function.update_self]; exact (show ℓ (c.eM a2) ≤ A a2 by simpa using hℓ (c.eM a2)).trans h2
    · rw [Function.update_of_ne (fun e => hj2 (c.eQ.injective e))]
      by_cases hj1 : j = c.i1
      · subst hj1; rw [Function.update_self]; exact (show ℓ (c.eM a1) ≤ A a1 by simpa using hℓ (c.eM a1)).trans h1
      · rw [Function.update_of_ne (fun e => hj1 (c.eQ.injective e))]
        have := hℓ (c.eQ j); simp at this; omega
  have hℓ1B : ∀ i, ℓ1 i ≤ B := by
    intro i; rw [hℓ1]
    simp only [Function.update_apply]; split_ifs <;> exact hℓB _
  set ℓ2 := embedF c.eQ ℓ1 (fun _ => Prog.lenBound c.Q L) with hℓ2
  have hl2 : XProg.lenBoundT (.frame c.eQ (.prog c.Q)) ℓ1 ≤ ℓ2 :=
    XProg.lenBoundT_frame_le c.eQ c.Q ℓ1 L hin
  have hℓ2B : ∀ i, ℓ2 i ≤ B := by
    intro i
    rw [hℓ2]
    rcases embedF_cases c.eQ ℓ1 (fun _ => Prog.lenBound c.Q L) i with ⟨_, h⟩ | ⟨j, _, h⟩
    · rw [h]; exact hℓ1B i
    · rw [h]; exact hLQ
  set tail3 : Prog c.K := .seq (.prim (.copy (c.eM flag) (c.eQ c.f)))
    (.seq (.prim (.copy (c.eM out) (c.eQ c.oQ))) (clears (c.eM 0) (List.ofFn c.eQ))) with htail3
  have hlf3 : tail3.LoopFree := ⟨trivial, trivial, lf_clears _ _⟩
  have hpc3 : pcount tail3 = c.kQ + 3 := by
    rw [htail3]; simp only [pcount, pcount_clears, List.length_ofFn]; omega
  refine ⟨?_, ?_⟩
  · show XProg.lenBoundT (.prog tail3)
      (XProg.lenBoundT (.frame c.eQ (.prog c.Q)) (Prog.lenBoundT head ℓ)) ≤ _
    rw [e1]
    refine (XProg.lenBoundT_mono (.prog tail3) hl2).trans ?_
    show Prog.lenBoundT (clears (c.eM 0) (List.ofFn c.eQ))
      (Prim.lenT (.copy (c.eM out) (c.eQ c.oQ)) (Prim.lenT (.copy (c.eM flag) (c.eQ c.f)) ℓ2)) ≤ _
    rw [lenBoundT_clears]
    intro t
    rcases c.tape_cases t with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [if_neg (c.eM_not_mem_Q j), Prim.lenT, vec_eM]
      by_cases ho : j = out
      · subst ho
        rw [Function.update_self, Function.update_self,
          Function.update_of_ne (c.eM_ne_eQ _ c.oQ).symm, hℓ2, embedF_apply_self]
      · rw [Function.update_of_ne (fun e => ho (c.eM.injective e)), Function.update_of_ne ho]
        by_cases hf : j = flag
        · subst hf
          rw [Function.update_self, Function.update_self, hℓ2, embedF_apply_self]
        · rw [Function.update_of_ne (fun e => hf (c.eM.injective e)), Function.update_of_ne hf,
            hℓ2, embedF_of_not_mem _ _ _ (fun j' => c.eM_ne_eQ j j' ∘ Eq.symm), hℓ1,
            Function.update_of_ne (c.eM_ne_eQ j c.i2), Function.update_of_ne (c.eM_ne_eQ j c.i1)]
          simpa using hℓ (c.eM j)
    · simp only [if_neg (c.eP_not_mem_Q j), Prim.lenT, vec_eP]
      rw [Function.update_of_ne (c.eM_ne_eP out j).symm,
        Function.update_of_ne (c.eM_ne_eP flag j).symm, hℓ2,
        embedF_of_not_mem _ _ _ (fun j' => (c.eP_ne_eQ j j').symm), hℓ1,
        Function.update_of_ne (c.eP_ne_eQ j c.i2), Function.update_of_ne (c.eP_ne_eQ j c.i1)]
      simpa using hℓ (c.eP j)
    · simp [c.eQ_mem_Q j]
  · show Prog.timeBoundT head ℓ +
      (XProg.timeBoundT (.frame c.eQ (.prog c.Q)) (Prog.lenBoundT head ℓ) +
        XProg.timeBoundT (.prog tail3)
          (XProg.lenBoundT (.frame c.eQ (.prog c.Q)) (Prog.lenBoundT head ℓ))) ≤ _
    rw [e1]
    have t1 : Prog.timeBoundT head ℓ ≤ 2 * (2 * (B + 2) + 5) :=
      timeT_lf head ⟨trivial, trivial⟩ hℓB
    have t2 := XProg.timeBoundT_frame_le c.eQ c.Q ℓ1 L hin
    have t3 : XProg.timeBoundT (.prog tail3) (XProg.lenBoundT (.frame c.eQ (.prog c.Q)) ℓ1) ≤
        (c.kQ + 3) * (2 * (B + (c.kQ + 3)) + 5) := by
      rw [← hpc3]
      exact timeT_lf tail3 hlf3 (fun i => (hl2 i).trans (hℓ2B i))
    omega

end Cfg

end Foundations.RSATDF.Gen

import Definitions.Def_Foundations_StreamSessions
/-! Boneh–Shoup Theorem 18.4. An arbitrary private-state machine alternates listen and verification requests against a stream of q+1 counter-token blocks. A final observer receives the full encoded result and oracle state. The reduction bounds its distinguishing advantage between the real PRF stream and independent uniform bits. -/
namespace Foundations.SessionHybrid
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing MultiTapeTM GlueP GGMHM ElGamalM SchnorrM.SchnorrImpl
abbrev Word := List Bool
def blocks (m : ℕ) : ℕ → Word → List Word
  | 0,_ => []
  | n+1,x => x.take m :: blocks m n (x.drop m)
def tag (m : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 41
  | n+1 => .prim (.snoc 41 true) ⨾ mvL 41 1 m ⨾ tag m n
def format (p m n : ℕ) : Prog 42 :=
  dropL 0 p ⨾ rd 1 (n*m) [] ⨾ putW 41 [false] ⨾ tag m n
def cap (p m n : ℕ) := p+2*(n*m)+1
noncomputable def prep (p m n : ℕ) := boundedM (format p m n) (cap p m n)

theorem tag_law (m n : ℕ) (s : Store 42) :
    run (tag m n) s 41=s 41 ++ StreamSessions.packed (blocks m n (s 1)) := by
  induction n generalizing s with
  | zero => simp [tag,run_nop,StreamSessions.packed,blocks]
  | succ n ih =>
    simp [tag,run_seq,ih,run_prim,Prim.apply,run_mvL (show (41:Fin 42)≠1 by decide),
      StreamSessions.packed,blocks,List.append_assoc]
theorem tag_shape (m n : ℕ) : (tag m n).LoopFree ∧ (tag m n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    exact ⟨⟨trivial,lf_mvL ..,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) ih.2)⟩
theorem shape (p m n : ℕ) : (format p m n).LoopFree ∧ (format p m n).CoinFree :=
  ⟨⟨lf_dropL ..,lf_rd ..,loopFree_putW ..,(tag_shape ..).1⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_dropL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_rd ..)
      (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (tag_shape ..).2))⟩
theorem prep_law (pw x : Word) (m n : ℕ) (hx : x.length=n*m) :
    (prep (frame pw).length m n).run (encodeTuple [pw,x])=PMF.pure (StreamSessions.enc (some (blocks m n x))) := by
  rw [prep,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by simp [cap,encodeTuple_cons,encodeTuple_nil,hx];omega)]
  rw [format,run_seq,run_dropL,run_seq,run_rd (show (1:Fin 42)≠0 by decide) _ x [] []
    (by simp [inputStore,encodeTuple_cons,encodeTuple_nil]) _ hx,run_seq,run_putW,tag_law]
  simp [StreamSessions.enc,inputStore]
theorem valid (m n : ℕ) (x : Word) (hx : x.length=n*m) :
    StreamSessions.ok m (n*(m+1)) (some (blocks m n x)) := by
  induction n generalizing x with
  | zero => simp [StreamSessions.ok,StreamSessions.packed,blocks]
  | succ n ih =>
    have can : m≤x.length := by rw [hx,Nat.succ_mul];omega
    have cut : (x.drop m).length=n*m := by simp [hx,Nat.succ_mul]
    obtain ⟨fit,len⟩ := ih (x.drop m) cut
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|tail
      · simp [can]
      · exact fit _ tail
    · change (true::(x.take m ++ StreamSessions.packed (blocks m n (x.drop m)))).length ≤ _
      simp [can,Nat.succ_mul];omega

noncomputable def test (p m n : ℕ) (A : Machine 2) (B : Machine) (pub : Word) :=
  (prep p m n).andThenLin ((StreamSessions.compiled m (n*(m+1)) A pub).andThenLin B)
noncomputable def observe (A : Machine 2) (B : Machine) (pub : Word) (xs : List Word) :=
  (A.runWith StreamSessions.oracle pub (some xs)).bind fun z => B.run (pairOut z.1 (StreamSessions.enc z.2))
theorem run_test (pw x pub : Word) (m n : ℕ) (A : Machine 2) (B : Machine) (hx : x.length=n*m) :
    (test (frame pw).length m n A B pub).run (encodeTuple [pw,x])=observe A B pub (blocks m n x) := by
  rw [test,Machine.run_andThenLin,prep_law _ _ _ _ hx,PMF.pure_bind,Machine.run_andThenLin,
    StreamSessions.bridge _ _ _ _ _ (valid m n x hx),PMF.bind_map]
  rfl

noncomputable def budget (p m n : ℕ) (A : Machine 2) (B : Machine) (pub : Word) :=
  500000*TokenPrediction.wire (cap p m n) (format p m n).pcount*
    (500000*(StreamSessions.factor m (n*(m+1)) A pub*A.cost)*B.cost)
theorem cost (p m n : ℕ) (A : Machine 2) (B : Machine) (pub : Word) :
    (test p m n A B pub).cost ≤ budget p m n A B pub := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_boundedM_le _ (shape ..).1 _))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (StreamSessions.cost ..))

noncomputable def prob (A : Machine 2) (B : Machine) (pub : Word) (m n : ℕ) (μ : PMF Word) :=
  ((μ.bind fun x => observe A B pub (blocks m n x)) [true]).toReal
theorem measure (A : Machine 2) (B : Machine) (pw pub : Word) (m n : ℕ) (μ : PMF Word)
    (sizes : ∀ x∈μ.support,x.length=n*m) :
    (test (frame pw).length m n A B pub).acceptProb (μ.map fun x => encodeTuple [pw,x]) = prob A B pub m n μ := by
  unfold Machine.acceptProb prob
  rw [PMF.bind_map]
  congr 2
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  exact run_test pw x pub m n A B (sizes x hx)

theorem hybrid (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I) (loss : 2^s*TokenPrediction.factor s p q ht ≤ 2^p.secBits)
    (A : Machine 2) (B : Machine) (pub : Word) :
    let g := PRFOutputBlocks.params s p (q+1)
    IndistBits s (budget (frame (PRG.paramsWord g)).length p.outLen (q+1) A B pub)
      (prob A B pub p.outLen (q+1) (TokenPrediction.stream s p I q ht))
      (prob A B pub p.outLen (q+1) (uniformWord ((q+1)*p.outLen))) := by
  let g := PRFOutputBlocks.params s p (q+1)
  let e := TokenPrediction.counters p.inLen (q+1) ht
  let J := PRFOutputBlocks.Generator.impl s p I (q+1) e
  let pw := PRG.paramsWord g
  let T := test (frame pw).length p.outLen (q+1) A B pub
  have well := PRFOutputBlocks.Generator.wellFormed s p I (q+1) e wf
  have sz : ∀ x∈(TokenPrediction.stream s p I q ht).support,x.length=(q+1)*p.outLen := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
    exact well _ (BitString.length_of_mem_support_uniformList hk) _ hx
  have he : PRG.realInstance g J = (TokenPrediction.stream s p I q ht).map (fun x => encodeTuple [pw,x]) := by
    simp [PRG.realInstance,TokenPrediction.stream,g,J,e,pw,PRG.challengeWord,PRFOutputBlocks.params,PMF.map_bind]
    rfl
  have hi : PRG.idealInstance g = (uniformWord ((q+1)*p.outLen)).map (fun x => encodeTuple [pw,x]) := rfl
  have h := PRFOutputBlocks.Reduction.secure s p I (q+1) e wf sec loss T
  change (2:ℝ)^s*(T.acceptProb (PRG.realInstance g J)-T.acceptProb (PRG.idealInstance g))^2 ≤ T.cost at h
  rw [he,measure A B pw pub _ _ _ sz,hi,measure A B pw pub _ _ _ (fun _ hx => BitString.length_of_mem_support_uniformList hx)] at h
  exact h.trans (by exact_mod_cast cost (frame pw).length p.outLen (q+1) A B pub)
end Foundations.SessionHybrid

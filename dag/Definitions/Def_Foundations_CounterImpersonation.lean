import Definitions.Def_Foundations_SessionGuess
import Definitions.Def_Foundations_CW_Adder
/-! Boneh–Shoup Theorem 18.4. A persistent machine has adaptive listen and verify access to q+1 counter tokens under a single random key. Distinct encodings require q+1 at most 2 to the input width. The observer reads a four-bit suffix that distinguishes successful sessions despite arbitrary adversary output. -/
namespace Foundations.CounterImpersonation
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing MultiTapeTM GlueP GGMHM ElGamalM
open StreamSessions (Word enc packed oracle)
def marker : Word := [true,true,true,false]
def program (n : ℕ) : Prog 42 :=
  CWA.revN 1 0 n ⨾ mvL 2 1 4 ⨾ putW 3 marker ⨾ .prim (.eq 2 3 41)
noncomputable def observer (n : ℕ) := boundedM (program n) n
theorem shape (n : ℕ) : (program n).LoopFree ∧ (program n).CoinFree :=
  ⟨⟨CWA.lf_revN ..,lf_mvL ..,loopFree_putW ..,trivial⟩,
    SchnorrM.SchnorrImpl.cf_seq (CWA.cf_revN ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..)
      (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) rfl))⟩
theorem reverse_dbl (w : Word) : (dbl w).reverse=dbl w.reverse := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [dbl_append,ih,List.append_assoc]
theorem separates (o : Word) (st : StreamSessions.State) :
    decide ((pairOut o (enc st)).reverse.take 4=marker)=st.isNone := by
  cases st with
  | none => simp [pairOut,enc,marker]
  | some xs =>
    simp only [pairOut,enc,List.reverse_append,List.reverse_cons,reverse_dbl]
    cases h : (packed xs).reverse with
    | nil => simp [marker]
    | cons x tail =>
      cases tail with
      | nil => cases x <;> simp [marker]
      | cons y tail => cases x <;> cases y <;> simp [marker]
theorem read_result (n : ℕ) (o : Word) (st : StreamSessions.State) (len : (pairOut o (enc st)).length≤n) :
    (observer n).run (pairOut o (enc st))=PMF.pure [st.isNone] := by
  rw [observer,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (len.trans (Nat.le_succ n))]
  simp [program,run_seq,run_prim,Prim.apply,run_putW,CWA.run_revN (show (1:Fin 42)≠0 by decide),
    run_mvL (show (2:Fin 42)≠1 by decide),inputStore,List.take_of_length_le len,separates]
def obsBound (n : ℕ) := (GGMHM.KM+6*3^42*65*241)*(3*n+30)^2
theorem obs_cost (n : ℕ) : (observer n).cost≤obsBound n := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [program,pcount,CWA.pcount_revN,pcount_mvL,pcount_putW,marker];omega
noncomputable def limit (m n : ℕ) (A : Machine 2) (pub : Word) :=
  StreamSessions.factor m (n*(m+1)) A pub*A.cost

theorem observed (m n : ℕ) (A : Machine 2) (pub x : Word) (sz : x.length=n*m) :
    SessionHybrid.observe A (observer (limit m n A pub)) pub (SessionHybrid.blocks m n x) =
      (A.runWith oracle pub (some (SessionHybrid.blocks m n x))).map (fun z => [z.2.isNone]) := by
  let xs := SessionHybrid.blocks m n x
  let D := StreamSessions.compiled m (n*(m+1)) A pub
  have bridge := StreamSessions.bridge m (n*(m+1)) A pub xs (SessionHybrid.valid m n x sz)
  unfold SessionHybrid.observe;rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  apply read_result
  have h : pairOut z.1 (enc z.2) ∈ (D.run (enc (some xs))).support := by
    rw [show D.run _ = _ from bridge];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  exact (ElGamalM.length_le_time_of_mem D _ _ h).trans
    ((MLoop.time_le_cost D).trans (StreamSessions.cost ..))

theorem measure (m n : ℕ) (A : Machine 2) (pub : Word) (μ : PMF Word) (ok : ∀ x∈μ.support,x.length=n*m) :
    SessionHybrid.prob A (observer (limit m n A pub)) pub m n μ = SessionGuess.wins A pub m n μ := by
  unfold SessionHybrid.prob SessionGuess.wins
  have e : (μ.bind fun x => SessionHybrid.observe A (observer (limit m n A pub)) pub (SessionHybrid.blocks m n x)) =
      (μ.bind fun x => (A.runWith oracle pub (some (SessionHybrid.blocks m n x))).map (fun z => z.2.isNone)).map (fun b => [b]) := by
    rw [PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro x hx;rw [observed _ _ _ _ _ (ok x hx),PMF.map_comp];rfl
  rw [e];simp [PMF.map_apply]

noncomputable def budget (pw m n : ℕ) (A : Machine 2) (pub : Word) :=
  500000*TokenPrediction.wire (SessionHybrid.cap pw m n) (SessionHybrid.format pw m n).pcount*
    (500000*(StreamSessions.factor m (n*(m+1)) A pub*A.cost)*obsBound (limit m n A pub))
theorem secure (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I) (loss : 2^s*TokenPrediction.factor s p q ht ≤ 2^p.secBits)
    (A : Machine 2) (pub : Word) (b : ℕ) (queries : SessionGuess.Budget (A.machine.runOracle A.time pub) b) :
    let g := PRFOutputBlocks.params s p (q+1)
    SessionGuess.wins A pub p.outLen (q+1) (TokenPrediction.stream s p I q ht) ≤
      (b:ℝ)/2^p.outLen + Real.sqrt ((budget (frame (PRG.paramsWord g)).length p.outLen (q+1) A pub:ℝ)/2^s) := by
  let g := PRFOutputBlocks.params s p (q+1)
  let len := (frame (PRG.paramsWord g)).length
  let B := observer (limit p.outLen (q+1) A pub)
  let K := budget len p.outLen (q+1) A pub
  have h := SessionHybrid.hybrid s p I q ht wf sec loss A B pub
  have well := PRFOutputBlocks.Generator.wellFormed s p I (q+1) (TokenPrediction.counters p.inLen (q+1) ht) wf
  have sizes : ∀ x∈(TokenPrediction.stream s p I q ht).support,x.length=(q+1)*p.outLen := by
    intro x hx
    obtain ⟨key,hkey,hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
    exact well _ (BitString.length_of_mem_support_uniformList hkey) _ hx
  dsimp only at h
  unfold IndistBits at h
  rw [show B=observer (limit p.outLen (q+1) A pub) from rfl,
    measure _ _ _ _ _ sizes,measure _ _ _ _ _ (fun _ hx => BitString.length_of_mem_support_uniformList hx)] at h
  have k : SessionHybrid.budget len p.outLen (q+1) A B pub ≤ K := by
    unfold SessionHybrid.budget K budget
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (obs_cost _))
  have sq := h.trans (show (SessionHybrid.budget len p.outLen (q+1) A B pub:ℝ)≤K by exact_mod_cast k)
  rw [mul_comm] at sq
  have bound := Real.le_sqrt_of_sq_le ((le_div_iff₀ (show 0<(2:ℝ)^s by positivity)).mpr sq)
  have ideal := SessionGuess.machine_ideal A pub p.outLen (q+1) b queries
  change _ ≤ _ + Real.sqrt ((K:ℝ)/2^s)
  linarith
end Foundations.CounterImpersonation

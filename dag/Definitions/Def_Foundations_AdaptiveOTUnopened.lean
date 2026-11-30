import Definitions.Def_Foundations_AdaptiveOTPrivacy

/-! Strong designated-item experiment for §11.6.4 with ideal-function keys.
Item zero is the unopened item (the public ordering is arbitrary). The
adversary receives all ciphertexts and every other decryption key, including
for items it has yet to request. The one-time encryption reduction builds
this complete view using a bounded tape formatter. -/
namespace Foundations.AdaptiveOTSessions
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib ElGamalM GGMHM
def cipher (I : Impl AE.sig) : Impl Cipher.sig where
  machine := I.machine
  deterministic i h := I.deterministic i (by fin_cases i <;> exact h)
def tailWord {n : ℕ} (key db : Fin n → W) := encodeTuple (List.ofFn key ++ List.ofFn db)
noncomputable def others (p : Cipher.Params) (I : Impl AE.sig) {n : ℕ} (msgs : Fin n → W) :=
  (draw n (fun _ => uniformWord p.keyLen)).bind fun keys => (publish p I keys msgs).map (tailWord keys)

noncomputable def exposed (p : Cipher.Params) (I : Impl AE.sig) {n : ℕ} (m : W) (msgs : Fin n → W) :=
  (draw (n+1) (fun _ => uniformWord p.keyLen)).bind fun keys =>
    (publish p I keys (Fin.cons m msgs)).map fun db => frame (db 0) ++ tailWord (fun i => keys i.succ) (fun i => db i.succ)

theorem expose_split (p : Cipher.Params) (I : Impl AE.sig) {n : ℕ} (m : W) (msgs : Fin n → W) :
    exposed p I m msgs = (others p I msgs).bind fun side =>
      (Cipher.cipherLaw p (cipher I) m).map fun c => frame c ++ side := by
  unfold exposed others Cipher.cipherLaw
  simp only [draw,publish,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,
    Function.comp_def,Fin.cons_zero,Fin.cons_succ]
  rw [PMF.bind_comm (uniformWord p.keyLen) (draw n _)]
  congr 1
  funext ks
  rw [PMF.bind_comm (draw n _) (uniformWord p.keyLen)]
  congr 1
  funext k
  simp only [← PMF.bind_pure_comp,Function.comp_def]
  exact PMF.bind_comm (AE.enc p I k m)
    (draw n (fun i => AE.enc p I (ks i) (msgs i))) (fun c cs => PMF.pure (frame c ++ tailWord ks cs))

def sideBound (n k t : ℕ) := n*(2*k+1)+n*(2*t+1)
theorem others_bound (p : Cipher.Params) (I : Impl AE.sig) {n : ℕ} (msgs : Fin n → W)
    (s : W) (hs : s∈(others p I msgs).support) :
    s.length ≤ sideBound n p.keyLen (I.machine AE.Alg.enc).time := by
  obtain ⟨ks,hks,hh⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
  have one (f : Fin n → W) (N : ℕ) (h : ∀ i, (f i).length≤N) :
      ((List.ofFn f).map fun w => 2*w.length+1).sum ≤ n*(2*N+1) := by
    rw [List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin n, (2*N+1) := Finset.sum_le_sum fun i _ => by
        change 2*(f i).length+1 ≤ _; gcongr;exact h i
      _ = _ := by simp
  have hk := one ks p.keyLen (fun i => (BitString.length_of_mem_support_uniformList (draw_support n _ _ hks i)).le)
  have hc := one cs (I.machine AE.Alg.enc).time (fun i => ElGamalR.length_out1_le I AE.Alg.enc _ _ _ (draw_support n _ _ hcs i))
  simpa [tailWord,ElGamalR.length_encodeTuple,sideBound] using Nat.add_le_add hk hc

def format (T : ℕ) (s : W) : Prog 42 := frmN 41 0 T ⨾ NumberKit.emitW 41 s
noncomputable def test (T : ℕ) (A : Machine) (s : W) := (pM (format T s) T).andThenLin A
def testBudget (T L : ℕ) := 500000*(KM*(T+(5*T+L+3)+1)^2)
theorem test_run (T : ℕ) (A : Machine) (s c : W) (hc : c.length≤T) :
    (test T A s).run c = A.run (frame c ++ s) := by
  rw [test,Machine.run_andThenLin,run_pM (format T s) ⟨lf_frmN ..,DHM.lf_emitW ..⟩
    (SchnorrM.SchnorrImpl.cf_seq (cf_frmN ..) (NumberKit.coinFree_emitW ..)) _ _ hc,PMF.pure_bind]
  simp only [format,run_seq,NumberKit.run_emitW]
  rw [run_frmN (by decide) T _ (by simpa [inputStore] using hc)]
  simp [inputStore]


theorem test_cost (T L : ℕ) (A : Machine) (s : W) (hs : s.length≤L) :
    (test T A s).cost ≤ testBudget T L*A.cost := by
  have h := cost_pM_le (format T s) ⟨lf_frmN ..,DHM.lf_emitW ..⟩ T
  simp only [format,pcount,pcount_frmN,DHM.pcount_emitW] at h
  apply (Machine.cost_andThenLin_le_mul ..).trans
  unfold testBudget
  gcongr
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem exposed_bound (p : Cipher.Params) (I : Impl AE.sig) (hc : Cipher.SemanticallySecure p (cipher I))
    {n : ℕ} (msgs : Fin n → W) (m v : W) (hm : Cipher.IsMsg p m) (hv : Cipher.IsMsg p v)
    (hl : m.length=v.length) (A : Machine) :
    |A.acceptProb (exposed p I m msgs) - A.acceptProb (exposed p I v msgs)| ≤
      Real.sqrt ((CipherFixedQuery.factor (cipher I) m.length : ℝ)*
        (testBudget (I.machine AE.Alg.enc).time (sideBound n p.keyLen (I.machine AE.Alg.enc).time)*A.cost)/2^p.secBits) := by
  let T := (I.machine AE.Alg.enc).time
  have h (z : W) : A.acceptProb (exposed p I z msgs) =
      prob (hidden p (cipher I) (others p I msgs) (test T A) z) (·=[true]) := by
    unfold Machine.acceptProb prob
    rw [show {w : W | w=[true]} = {[true]} by rfl,PMF.toOuterMeasure_apply_singleton,expose_split,PMF.bind_bind]
    congr 2
    apply congrArg (PMF.bind _)
    funext s
    rw [PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro c hmem
    obtain ⟨k,hk,hc⟩ := (PMF.mem_support_bind_iff ..).mp hmem
    exact (test_run T A s c (ElGamalR.length_out1_le I AE.Alg.enc _ _ _ hc)).symm
  rw [h,h]
  simpa using unopened_bits p (cipher I) hc m v hm hv hl (others p I msgs) (test T A)
    (testBudget T (sideBound n p.keyLen T)*A.cost) (fun s hs => test_cost T _ A s (others_bound p I msgs s hs))

end Foundations.AdaptiveOTSessions

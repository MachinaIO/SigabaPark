import Definitions.Def_Foundations_CBC_RedLaw
import Definitions.Def_Foundations_DistinctECBQueryBound

/-! A native block-oracle traversal for variable-length ECB challenges. The view
contains the unprocessed suffix and the ciphertext prefix. Clearing the CBC
chaining register between calls makes each block query the plaintext block. -/
namespace Foundations.DistinctECBTraversal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
abbrev W := List Bool

def reset : Prog 42 := .prim (.clear 33)

theorem reset_law (x r c a : W) : reset.run (CBCR.VR x r c a)=CBCR.VR x r [] a := by
  funext i
  by_cases h : i=33 <;> simp [reset,run_prim,Prim.apply,CBCR.VR_apply,h]

noncomputable def stepM (p : Cipher.Params) (n : ℕ) :=
  (CBCR.roundM p n).seq (liftOps (ops' := 1) (viewPhase Mc0 reset))
noncomputable def stepF (p : Cipher.Params) (n : ℕ) (s : Store (nT Mc0)) :=
  CBCR.roundF p n s >>= vF reset
noncomputable def stepTime (p : Cipher.Params) (n : ℕ) :=
  CBCR.tR p n + reset.timeBoundT (ℓg p n n)

theorem stable (p : Cipher.Params) (n : ℕ) {s t : Store (nT Mc0)}
    (hs : CBCR.PR p n s) (ht : Supp (vF reset s) t) : CBCR.PR p n t := by
  obtain ⟨q,x,r,c,a,inv,rfl⟩ := hs
  rw [supp_view _ (by rfl : reset.CoinFree) ht,reset_law]
  exact ⟨q,x,r,[],a,⟨inv.1,by simp,inv.2.2⟩,rfl⟩

theorem rounds (p : Cipher.Params) (n L : ℕ) :
    SRuns (repM (stepM p n) mN L) (L*stepTime p n+tN p n n) (CBCR.PR p n)
      (repF (stepF p n) (vF (Prog.nop (2:Fin 42))) L) := by
  have sr := ((srunsView Mc0 reset (wf_of_lf _ trivial) (ℓg p n n)).lift (ops' := 1)).mono le_rfl
    (P' := CBCR.PR p n) (by rintro s ⟨q,x,r,c,a,inv,rfl⟩;rw [G_comp];exact CBCR.fits_VR p n inv)
  have st := (CBCR.srRound p n).seq sr (fun _ hs _ ha => CBCR.supp_round p n hs ha)
  apply SRuns.rep st (CBCR.srN p n) _ L
  intro s hs a ha
  obtain ⟨u,h₁,h₂⟩ := MRoutine.supp_bind ha
  exact stable p n (CBCR.supp_round p n hs h₁) h₂

private theorem xor_empty (x : W) : OTP.xorWord x []=x := by induction x <;> simp_all

theorem law (p : Cipher.Params) (n : ℕ) (hn : 0<n) (f : W → W) (hf : ∀ x : W,x.length=n → (f x).length=n)
    (q msg : W) : ∀ (L : ℕ) (xs : List W) (a : W), xs.length≤L → (∀ x∈xs,x.length=n) →
    ProbOracleComp.runWith (PRF.evalOracle n (fun x => PMF.pure (f x)))
      (repF (stepF p n) (vF (Prog.nop (2:Fin 42))) L (G Mc0 q (CBCR.VR msg xs.flatten [] a))) () =
      PMF.pure (G Mc0 q (CBCR.VR msg [] [] (a++(xs.map f).flatten)),()) := by
  let g := fun x => PMF.pure (f x)
  have hg : PRFMAC.DetFun n n g := fun x hx => ⟨_,hf x hx,rfl⟩
  intro L
  induction L with
  | zero =>
    intro xs a hl hw
    obtain rfl : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [repF,runWith_vF _ _ (cf_nop' _),run_nop]
  | succ L ih =>
    intro xs a hl hw
    rw [repF,ProbOracleComp.runWith_bind,stepF,ProbOracleComp.runWith_bind]
    cases xs with
    | nil =>
      rw [List.flatten_nil,CBCR.law_round_nil,PMF.pure_bind]
      simp only [runWith_vF _ _ (by rfl : reset.CoinFree),reset_law,PMF.pure_bind]
      exact ih [] a (by simp) (by simp)
    | cons x xs =>
      have hx := hw x (.head ..)
      have len : n≤(x::xs).flatten.length := by simp [hx]
      have ne : (x::xs).flatten≠[] := fun h => by rw [h] at len;simp at len;omega
      obtain ⟨y,_,he,hr⟩ := CBCR.law_round_cons p n g hg q msg (x::xs).flatten [] a ne len ()
      have hq : CBCR.qW n (x::xs).flatten []=x := by simp [CBCR.qW,xor_empty,List.take_left' hx]
      rw [hq] at he
      obtain rfl : f x=y := (PMF.mem_support_pure_iff _ _).mp (he ▸ (PMF.mem_support_pure_iff _ _).mpr (rfl : f x=f x))
      rw [hr,PMF.pure_bind]
      simp only [runWith_vF _ _ (by rfl : reset.CoinFree),reset_law,PMF.pure_bind,List.flatten_cons,List.drop_left' hx]
      simpa [List.append_assoc] using ih xs (a++f x) (by simpa using hl) (fun z hz => hw z (.tail x hz))

end Foundations.DistinctECBTraversal

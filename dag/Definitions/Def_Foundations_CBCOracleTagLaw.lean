import Definitions.Def_Foundations_CBCOracleTagPhases

/-! # The CBC oracle routine queries exactly the chained inputs of the tag computation -/
namespace Foundations.CBCOracleTagLaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W last start reject)
open CBCOracleTagPhases (params prog)

theorem rounds (p : Cipher.Params) (n : ℕ) (hn : 0<n) (f : W → W)
    (hf : ∀ x : W,x.length=n → (f x).length=n) (q msg : W) (k : ℕ)
    (xs : List W) (width : ∀ x ∈ xs,x.length=n) (bound : xs.length ≤ k) (c pad : W) (u : Unit) :
    let g := fun x => PMF.pure (f x)
    let O := PRF.evalOracle n g
    (ProbOracleComp.runWith O
      (repF (CBCR.roundF p n) (vF (Prog.nop (2:Fin 42))) k (G Mc0 q (CBCR.VR msg xs.flatten c pad))) u).bind
      (fun z => ProbOracleComp.runWith O (vF last z.1) z.2) =
      PMF.pure (G Mc0 q (lv (CBCTagTape.digest f c xs) [true]),u) := by
  dsimp only
  induction k generalizing xs c pad with
  | zero =>
    obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by omega)
    rw [repF,runWith_vF _ _ (cf_nop' _),run_nop,PMF.pure_bind,runWith_vF _ _ CBCOracleTagTape.last_flags.2,CBCOracleTagTape.run_last]
    rfl
  | succ k ih =>
    rw [repF,ProbOracleComp.runWith_bind,PMF.bind_bind]
    cases xs with
    | nil =>
      rw [List.flatten_nil,CBCR.law_round_nil,PMF.pure_bind]
      exact ih [] (by simp) (by simp) _ _
    | cons x xs =>
      have hx := width x (by simp)
      have hw : ∀ y ∈ xs,y.length=n := fun y h => width y (by simp [h])
      have htake : (x++xs.flatten).take n=x := by rw [←hx,List.take_left]
      have hdrop : (x++xs.flatten).drop n=xs.flatten := by rw [←hx,List.drop_left]
      have hlen : n ≤ (x++xs.flatten).length := by simp [hx]
      obtain ⟨y,hy,hfy,hr⟩ := CBCR.law_round_cons p n (fun x => PMF.pure (f x))
        (fun x h => ⟨f x,hf x h,rfl⟩) q msg (x++xs.flatten) c pad (by intro h;rw [h] at hlen;simp at hlen;omega) hlen u
      have ey : f (OTP.xorWord x c)=y := by
        have mem : f (CBCR.qW n (x++xs.flatten) c) ∈ (PMF.pure y).support := hfy ▸ (by simp)
        simpa [CBCR.qW,htake] using mem
      rw [List.flatten_cons,hr,PMF.pure_bind]
      dsimp only
      rw [hdrop,ih xs hw (by simpa using bound),←ey]
      rfl

def answer (n L : ℕ) (hn : 0<n) (f : W → W) (q : W) :=
  if q.length=n*L then CBCTagTape.digest f (List.replicate n false) (ANSIRawMachine.chunk n hn q) else []

theorem law (n L : ℕ) (hn : 0<n) (f : W → W) (hf : ∀ x : W,x.length=n → (f x).length=n) (q : W) (u : Unit) :
    ProbOracleComp.runWith (PRF.evalOracle n (fun x => PMF.pure (f x)))
      (prog n L (G Mc0 q (lv [] [true]))) u=PMF.pure (G Mc0 q (lv (answer n L hn f q) [true]),u) := by
  let p := params n L
  rw [prog,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  dsimp only
  rw [eT_out,eT_in,G_zero,update_G,runWith_vF _ _ (CBCOracleTagTape.flags ..).2]
  change (PMF.pure (G Mc0 q ((CBCOracleTagTape.init n (n*L)).run (W1 p q)),u)).bind _=_
  rw [CBCOracleTagTape.run_init _ _ _ _ ((CBCOracleTagPhases.len_bound n L).trans (maxL_le_Lq p)),PMF.pure_bind]
  dsimp only
  rw [ProbOracleComp.runWith_bind]
  by_cases h : q.length=n*L
  · obtain ⟨flat,hw,cnt⟩ := ANSIRawMachine.chunks n hn q ⟨L,h⟩
    rw [h,Nat.mul_div_cancel_left _ hn] at cnt
    simp only [h,ite_true,answer,start]
    simpa only [flat] using rounds p n hn f hf q q L _ hw cnt.le (List.replicate n false) [] u
  · simp only [h,ite_false,answer,reject]
    exact rounds p n hn f hf q [] L [] (by simp) (by simp) [] [] u

end Foundations.CBCOracleTagLaw

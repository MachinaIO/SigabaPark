import Definitions.Def_Foundations_BonehBoyenSigningSlot
import Definitions.Def_Foundations_SigmaConcurrent

/-! # Adaptive signing loss with a query cap
Each answered signing query spends one sampling factor. Rejections preserve
the journal and its remaining budget. The bound applies to the joint law of
the adversary output and all message/signature pairs, so the verifier and
strong-forgery freshness test may inspect the full interaction.
-/
namespace Foundations.BonehBoyen.AdaptiveForgery
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal
abbrev Journal := List (Word × Word)
abbrev Port := Fin 1 × Word

noncomputable def oracle (p : Signature.Params) (Q : ℕ) (sign : Word → PMF Word)
    (q : Port) (l : Journal) : PMF (Word × Journal) :=
  if Signature.IsMsg p q.2 ∧ l.length<Q then (sign q.2).map fun w => (w,l++[(q.2,w)])
  else PMF.pure ([],l)

theorem native (p : Signature.Params) (I : Impl Signature.sig) (Q : ℕ) (sk : Word) :
    oracle p Q (Signature.sign p I sk) = Signature.signOracle p I (some Q) sk := by
  funext q l
  simp [oracle,Signature.signOracle]

theorem adaptive {α : Type} (p : Signature.Params) (Q : ℕ) (s t : Word → PMF Word)
    (c : ℝ≥0∞) (hc : 1≤c)
    (hs : ∀ m, Signature.IsMsg p m → ∀ w, s m w ≤ c*t m w)
    (P : ProbOracleComp (fun _ : Port => Word) α) (l : Journal) (z : α × Journal) :
    (ProbOracleComp.runWith (oracle p Q s) P l) z ≤
      c^(Q-l.length)*(ProbOracleComp.runWith (oracle p Q t) P l) z := by
  have power (n : ℕ) : 1 ≤ c^n := one_le_pow₀ hc
  induction P using ProbOracleComp.induction generalizing l with
  | pure a =>
    simpa only [ProbOracleComp.runWith_pure,one_mul] using
      (mul_le_mul_left (power (Q-l.length)) ((PMF.pure (a,l)) z))
  | sample_bind n k ih =>
    rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind,PMF.bind_apply,PMF.bind_apply,
      ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    apply (mul_le_mul_right (ih i l) _).trans_eq
    ac_rfl
  | query_bind q k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    by_cases legal : Signature.IsMsg p q.2 ∧ l.length<Q
    · simp only [oracle,ite_eq_left legal,PMF.bind_map,PMF.bind_apply,Function.comp_apply,← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro w
      have split : Q-l.length=Q-(l++[(q.2,w)]).length+1 := by simp;omega
      exact (mul_le_mul (hs _ legal.1 w) (ih w (l++[(q.2,w)])) (by positivity) (by positivity)).trans_eq (by rw [split,pow_succ];ac_rfl)
    · simpa only [oracle,ite_eq_right legal,PMF.pure_bind] using ih [] l

noncomputable def ideal (g : Group) (a b : Fin g.q) (H : Pairing.BasePoint) (w : Word) :=
  (BB.sign g ⟨a,b,H⟩ (val w)).map fun s => SignMachine.signature g s.1 s.2

theorem signPoint (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (a b : Fin g.q) (H : Pairing.BasePoint)
    (hH : CurvePoint.reduced g.curve H) (m : Word) (hm : m.length=l) (w : Word) :
    Signature.sign p I (RandomSigner.skWord g a b H) m w ≤
      ENNReal.ofReal (1+((g.q-1 : ℕ):ℝ)/2^t)*ideal g a b H m w := by
  have hval : val m<2^l := by rw [←hm];exact val_lt _
  have hqv : val m<g.q := hval.trans_le ((Nat.pow_le_pow_right (by decide) hl).trans
    (Nat.log2_self_le (by omega)))
  let v : Fin g.q := ⟨val m,hqv⟩
  have enc : toBits l v.val=m := by rw [←hm];exact toBits_val _
  have bound := SignerLoss.observation g hv hq p I l t hi hl a b v hval H hH
    (fun x => if w=x then 1 else 0) (fun x => by split <;> simp)
  rw [enc] at bound
  classical
  simp only [mul_ite,mul_one,mul_zero,tsum_ite_eq,tsum_ite_eq'] at bound
  apply bound.trans_eq
  congr 1
  rw [ideal,PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases e : w = SignMachine.signature g x.1 x.2 <;> simp [e,Ne.symm,eq_comm,v]

/-- The complete verification continuation of the native forgery experiment. -/
noncomputable def verdict (p : Signature.Params) (I : Impl Signature.sig) (pk : Word)
    (r : Word × Journal) : PMF Signature.Outcome :=
  match decodeArgs 2 r.1 with
  | some [m,σ] => (Signature.verify p I pk m σ).map fun v => (some (m,σ),r.2,v)
  | _ => PMF.pure (none,r.2,[])

theorem post {α β : Type} {μ ν : PMF α} (c : ℝ≥0∞)
    (h : ∀ a, μ a ≤ c*ν a) (f : α → PMF β) (z : β) :
    μ.bind f z ≤ c*ν.bind f z := by
  rw [PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  exact (mul_le_mul_left (h a) _).trans_eq (mul_assoc ..)

theorem fixed_forgery (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t Q : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (a b : Fin g.q) (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H)
    (pk : Word) (A : Machine 1) (z : Signature.Outcome) :
    let input := encodeTuple [Signature.paramsWord p,pk]
    let sk := RandomSigner.skWord g a b H
    ((A.runWith (Signature.signOracle p I (some Q) sk) input []).bind (verdict p I pk)) z ≤
      ENNReal.ofReal (1+((g.q-1 : ℕ):ℝ)/2^t)^Q *
        ((A.runWith (oracle p Q (ideal g a b H)) input []).bind (verdict p I pk)) z := by
  dsimp only
  rw [← native]
  apply post
  intro r
  have hc : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1+((g.q-1:ℕ):ℝ)/2^t) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_right (by positivity)
  exact adaptive p Q _ _ _ hc (fun m hm => signPoint g hv hq p I l t hi hl a b H hH m (lens m hm))
    (A.machine.runOracle A.time _) [] r

end Foundations.BonehBoyen.AdaptiveForgery

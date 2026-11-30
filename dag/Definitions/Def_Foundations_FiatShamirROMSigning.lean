import Definitions.Def_Foundations_FiatShamirROMProgramming
import Definitions.Def_Foundations_ROMSignature

/-! # The signing-oracle hybrid of Boneh–Shoup Theorems 19.7 and 19.16
A signing query hashes the framed message and commitment. Both experiments retain the
message/signature history for the fresh-message test. The programmable signer samples a
Sigma transcript from the public key and writes its challenge into the shared table.
The bound covers private-coin adaptive machines and any subsequent forgery check on their
joint output and state. It is the signing-simulation term of the reduction. -/
namespace Foundations.FiatShamirROMSigning
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability
open scoped ENNReal
abbrev S := ROM.Table × ROM.State

noncomputable def answer {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (ps : Signature.Params) (x : R.X) (y : R.Y) (sim : Bool) (q : Query) (s : S) :
    PMF (Word × S) :=
  if q.1 = 0 then
    if Signature.IsMsg ps q.2 then
      (if sim then simulated p I y s.2 q.2 else real p I h x y s.2 q.2).map
        fun v => (v.1,s.1 ++ [(q.2,v.1)],v.2)
    else PMF.pure ([],s)
  else (ROM.hash h true q.2 s.2).map fun v => (v.1,s.1,v.2)

theorem grow {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (ps : Signature.Params) (x : R.X) (y : R.Y) (q : Query) (s : S)
    (r) (hr : r ∈ (answer p I h ps x y true q s).support) : r.2.2.table.length ≤ s.2.table.length+1 := by
  unfold answer at hr
  split at hr
  · split at hr
    · simp only [ite_true,simulated,PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at hr
      obtain ⟨_,⟨_,_,_,_,rfl⟩,rfl⟩ := hr
      simp [result,program,record]
    · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
  · rename_i op
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact sim_growth R p I h q s.2 v (by simpa [handler,op] using hv)

theorem signing_hybrid {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (len : h.outLen=p.chalLen) (ps : Signature.Params) (x : R.X) (y : R.Y)
    (xy : R.rel x y) (δ η : ℝ≥0∞)
    (unpred : Unpredictable (R := R) p I δ)
    (approx : ∀ c, IsChal p c → CloseTo (honestGiven p I x y c) (simulate p I y c) η)
    (fits : ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I x y).support,
      (coordinate m ts.1).length ≤ h.maxInput)
    (A : Machine 2) (Q k : ℕ)
    (total : (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY y])).IsQueryBounded Q)
    (signs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY y])) k) :
    let input := encodeTuple [Signature.paramsWord ps,R.encY y]
    CloseTo (A.runWith (answer p I h ps x y false) input ([],empty))
      (A.runWith (answer p I h ps x y true) input ([],empty)) (k*(Q*δ+η)) := by
  apply adaptive (fun s : S => s.2.table.length) _ _ (Q*δ+η) Q _ (grow p I h ps x y)
    _ _ total _ signs _ (by simp [empty])
  intro q s hs
  by_cases op : q.1 = 0
  · simp only [answer,op,ite_true,proofCost,Nat.cast_one,one_mul]
    by_cases legal : Signature.IsMsg ps q.2
    · simp only [legal,ite_true,Bool.false_eq_true,ite_false]
      apply CloseTo.map
      have first := (programming_step p I h len δ unpred x y xy s.2 q.2 (fits q.2 legal)).mono
        (mul_le_mul' (show (s.2.table.length : ℝ≥0∞) ≤ Q by exact_mod_cast hs) (le_refl δ))
      apply first.trans
      rw [programmed_transcript]
      exact CloseTo.bind_right _ fun c hc =>
        (approx c (BitString.length_of_mem_support_uniformList hc)).map _
    · simp only [legal,ite_false]; exact (CloseTo.refl _).mono zero_le
  · simp only [answer,op,ite_false,proofCost,Nat.cast_zero,zero_mul]; exact CloseTo.refl _

end Foundations.FiatShamirROMSigning

namespace Foundations.FiatShamirROMSigning
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability
open scoped ENNReal

noncomputable def finish (h : ROM.Params) (ps : Signature.Params) (J : ROMSignature.Implementation)
    (pk : Word) (out : Word × S) : PMF Signature.Outcome :=
  match decodeArgs 2 out.1 with
  | some [m,sg] => (ROMSignature.verify h ps J pk m sg out.2.2).map fun v => (some (m,sg),out.2.1,v.1)
  | _ => PMF.pure (none,out.2.1,[])

variable {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (ps : Signature.Params) (J : ROMSignature.Implementation)

/-- The secret-key encoding can include the public statement. Key generation uses
the supplied key distribution and leaves the common oracle in its initial state. -/
def KeyLaw (D : PMF (R.X × R.Y)) (sk : R.X × R.Y → Word) :=
  ROMSignature.keyGen h ps J empty = D.map fun xy => ((R.encY xy.2, sk xy),empty)

def SignLaw (D : PMF (R.X × R.Y)) (sk : R.X × R.Y → Word) :=
  ∀ xy ∈ D.support, ∀ m, Signature.IsMsg ps m → ∀ s,
    ROMSignature.sign h ps J (sk xy) m s = real p I h xy.1 xy.2 s m

noncomputable def simulatedGame (D : PMF (R.X × R.Y)) (A : Machine 2) : PMF Signature.Outcome :=
  (D.map Prod.snd).bind fun y =>
    (A.runWith (fun q (s : S) => if q.1=0 then
      if Signature.IsMsg ps q.2 then (simulated p I y s.2 q.2).map fun v => (v.1,s.1++[(q.2,v.1)],v.2)
      else PMF.pure ([],s)
      else (ROM.hash h true q.2 s.2).map fun v => (v.1,s.1,v.2))
      (encodeTuple [Signature.paramsWord ps,R.encY y]) ([],empty)).bind (finish h ps J (R.encY y))

theorem stable_hybrid (D : PMF (R.X × R.Y)) (sk : R.X × R.Y → Word) (kg : KeyLaw h ps J D sk)
    (sign : SignLaw p I h ps J D sk) (valid : ∀ xy ∈ D.support, R.rel xy.1 xy.2)
    (len : h.outLen=p.chalLen) (δ η : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (approx : ∀ xy ∈ D.support, ∀ c, IsChal p c →
      CloseTo (honestGiven p I xy.1 xy.2 c) (simulate p I xy.2 c) η)
    (fits : ∀ xy ∈ D.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ h.maxInput)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ D.support,
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])).IsQueryBounded Q)
    (signs : ∀ xy ∈ D.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])) k) :
    CloseTo (ROMSignature.forgeExp h ps J none A) (simulatedGame p I h ps J D A) (k*(Q*δ+η)) := by
  unfold ROMSignature.forgeExp simulatedGame
  rw [kg,PMF.bind_map,PMF.bind_map]
  apply CloseTo.bind_right
  intro xy hxy
  have hop := (signing_hybrid p I h len ps xy.1 xy.2 (valid xy hxy) δ η unpred
    (approx xy hxy) (fits xy hxy) A Q k (total xy hxy) (signs xy hxy)).bind_left (finish h ps J (R.encY xy.2))
  let O := fun q : Fin 1 × Word => fun s : S =>
    if Signature.IsMsg ps q.2 ∧ (none : Option ℕ).all (fun n => decide (s.1.length < n)) then
      (ROMSignature.sign h ps J (sk xy) q.2 s.2).map fun v => (v.1,s.1++[(q.2,v.1)],v.2)
    else PMF.pure ([],s)
  have same : (fun q : Query => Fin.lastCases (liftGame (ROM.hash h true q.2))
      (fun i : Fin 1 => O (i,q.2)) q.1) = answer p I h ps xy.1 xy.2 false := by
    funext q s
    rcases q with ⟨j,m⟩
    fin_cases j
    · change O (0,m) s = _
      by_cases legal : Signature.IsMsg ps m <;> simp [O,answer,legal,sign xy hxy m]
    · rfl
  unfold runAdversary
  change CloseTo ((A.runWith (fun q : Query => Fin.lastCases (liftGame (ROM.hash h true q.2))
    (fun i : Fin 1 => O (i,q.2)) q.1) _ _).bind (finish h ps J (R.encY xy.2))) _ _
  rw [same]; exact hop

end Foundations.FiatShamirROMSigning

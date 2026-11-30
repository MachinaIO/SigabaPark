import Definitions.Def_Foundations_FiatShamirROMSigning

/-! # Honest eavesdropped identification transcripts for Fiat–Shamir signing
The signature experiment can draw one honest conversation for each legal signing
request, install its challenge at the framed message and commitment, and return its
commitment and response. Only unpredictable commitments enter this hop of Theorem
19.16. The public adversary and final verification use the same ROM state. -/
namespace Foundations.FSEavesdropSigning
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMSigning Probability
open scoped ENNReal

noncomputable def eavesdrop (p : SigmaProtocol.Params) (h : ROM.Params) (ps : Signature.Params)
    (conversations : PMF (Word × Word × Word)) (q : Query) (s : S) : PMF (Word × S) :=
  if q.1=0 then
    if Signature.IsMsg ps q.2 then conversations.map fun (t,c,z) =>
      let v := result s.2 q.2 (t,z) c
      (v.1,s.1++[(q.2,v.1)],v.2)
    else PMF.pure ([],s)
  else (ROM.hash h true q.2 s.2).map fun v => (v.1,s.1,v.2)

variable {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)

theorem conv (x : R.X) (y : R.Y) (s : ROM.State) (m : Word) :
    (convLaw p I x y).map (fun (t,c,z) => result s m (t,z) c) = programmed p I x y s m := by
  simp [convLaw,programmed_transcript,PMF.map_comp,PMF.map_bind,Function.comp_def]

include R I in
theorem growth (h : ROM.Params) (ps : Signature.Params) (C : PMF (Word × Word × Word))
    (q : Query) (s : S) r (hr : r ∈ (eavesdrop p h ps C q s).support) :
    r.2.2.table.length ≤ s.2.table.length+1 := by
  unfold eavesdrop at hr
  split at hr
  · split at hr
    · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      simp [result,program,record]
    · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
  · rename_i op
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact sim_growth R p I h q s.2 v (by simpa [handler,op] using hv)

theorem signing_hybrid {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (len : h.outLen=p.chalLen) (ps : Signature.Params) (x : R.X) (y : R.Y)
    (xy : R.rel x y) (δ : ℝ≥0∞)
    (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I x y).support,
      (coordinate m ts.1).length ≤ h.maxInput)
    (A : Machine 2) (Q k : ℕ)
    (total : (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY y])).IsQueryBounded Q)
    (signs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY y])) k) :
    let input := encodeTuple [Signature.paramsWord ps,R.encY y]
    CloseTo (A.runWith (answer p I h ps x y false) input ([],empty))
      (A.runWith (eavesdrop p h ps (convLaw p I x y)) input ([],empty)) (k*(Q*δ)) := by
  apply adaptive (fun s : S => s.2.table.length) _ _ (Q*δ) Q _ (growth (R := R) p I h ps _)
    _ _ total _ signs _ (by simp [empty])
  intro q s hs
  by_cases op : q.1 = 0
  · simp only [answer,eavesdrop,op,ite_true,proofCost,Nat.cast_one,one_mul]
    by_cases legal : Signature.IsMsg ps q.2
    · simp only [legal,ite_true,Bool.false_eq_true,ite_false]
      have first := (programming_step p I h len δ unpred x y xy s.2 q.2 (fits q.2 legal)).mono
        (mul_le_mul' (show (s.2.table.length : ℝ≥0∞) ≤ Q by exact_mod_cast hs) (le_refl δ))
      rw [← conv p I x y s.2 q.2] at first
      simpa [PMF.map_comp,Function.comp_def] using
        first.map (fun v => (v.1,s.1++[(q.2,v.1)],v.2))
    · simp only [legal,ite_false]; exact (CloseTo.refl _).mono zero_le
  · simp only [answer,eavesdrop,op,ite_false,proofCost,Nat.cast_zero,zero_mul]; exact CloseTo.refl _

noncomputable def game (h : ROM.Params) (ps : Signature.Params) (J : ROMSignature.Implementation)
    (D : PMF (R.X × R.Y)) (A : Machine 2) :=
  D.bind fun xy =>
    (A.runWith (eavesdrop p h ps (convLaw p I xy.1 xy.2))
      (encodeTuple [Signature.paramsWord ps,R.encY xy.2]) ([],empty)).bind (finish h ps J (R.encY xy.2))

variable (h : ROM.Params) (ps : Signature.Params) (J : ROMSignature.Implementation)

theorem stable_hybrid (D : PMF (R.X × R.Y)) (sk : R.X × R.Y → Word) (kg : KeyLaw h ps J D sk)
    (sign : SignLaw p I h ps J D sk) (valid : ∀ xy ∈ D.support, R.rel xy.1 xy.2)
    (len : h.outLen=p.chalLen) (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ xy ∈ D.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ h.maxInput)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ D.support,
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])).IsQueryBounded Q)
    (signs : ∀ xy ∈ D.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])) k) :
    CloseTo (ROMSignature.forgeExp h ps J none A) (game p I h ps J D A) (k*(Q*δ)) := by
  unfold ROMSignature.forgeExp game
  rw [kg,PMF.bind_map]
  apply CloseTo.bind_right
  intro xy hxy
  have hop := (signing_hybrid p I h len ps xy.1 xy.2 (valid xy hxy) δ unpred
    (fits xy hxy) A Q k (total xy hxy) (signs xy hxy)).bind_left (finish h ps J (R.encY xy.2))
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

end Foundations.FSEavesdropSigning

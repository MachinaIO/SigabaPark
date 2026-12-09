import Definitions.Def_Foundations_OAEPPlusReject
import Definitions.Def_Foundations_SAEPPlusRSA

/-! # Full adaptive CCA game hop for the two checksum paddings
Only previously unseen checksum validations are forced to reject. This
hop includes key sampling, all three adversary ports, challenge replays,
RSA range checks or public TDF re-evaluation, and the final ROM state. -/
namespace Foundations.OAEPChecksumGames
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPPlusROM
open scoped ENNReal

private theorem steps {I S α : Type} (L H : I → StateT S PMF Word) (ε : ℝ≥0∞)
    (localLaw : ∀ i s,CloseTo (L i s) (H i s) ε)
    (P : ProbOracleComp (fun _ : I => Word) α) (n : ℕ) (bound : P.IsQueryBounded n) (s : S) :
    CloseTo (ProbOracleComp.runWith L P s) (ProbOracleComp.runWith H P s) (n*ε) := by
  induction bound generalizing s with
  | pure a n => exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      change CloseTo (ProbOracleComp.runWith L (ProbOracleComp.sample (OracleComp.query m) >>= cont) s)
        (ProbOracleComp.runWith H (ProbOracleComp.sample (OracleComp.query m) >>= cont) s) _
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      exact CloseTo.bind_right _ (fun a _ => ih a s)
    | inr i =>
      change CloseTo ((L i s).bind _) ((H i s).bind _) _
      apply ((localLaw i s).bind (fun z _ => ih z.1 z.2)).mono
      change ε + n*ε ≤ ((n+1:ℕ):ℝ≥0∞)*ε
      simp [add_mul,add_comm]

theorem clients (p : ROM.Params) (valid : Word → Bool) (enc : Word → ROM.Game Word)
    (dec dec' : Word → ROM.Game (Option Word)) (ε : ℝ≥0∞)
    (diff : ∀ x st, CloseTo (dec x st) (dec' x st) ε) (b : Bool)
    (A : Machine 3) (input : Word) (st : List Word × ROM.State) :
    CloseTo (ROM.runAdversary p A (scheme valid enc dec b) input st)
      (ROM.runAdversary p A (scheme valid enc dec' b) input st) (A.time*ε) := by
  apply steps _ _ _ _ _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
  rintro ⟨op,x⟩ s
  refine Fin.lastCases ?_ (fun o => ?_) op
  · exact (CloseTo.refl _).mono zero_le
  · simp only [Fin.lastCases_castSucc]
    unfold scheme
    split
    · exact (CloseTo.refl _).mono zero_le
    · split
      · exact (CloseTo.refl _).mono zero_le
      · exact (diff x s.2).map _

noncomputable def tdfDec (w : Widths) (D : Trapdoor) (pk sk y : Word) : ROM.Game (Option Word) := do
  let x ← StateT.lift (TDF.invert D.t D.impl sk y)
  let v ← StateT.lift (TDF.eval D.t D.impl pk x)
  if v=y then OAEPPlusReject.read false true w x else pure none

noncomputable def plusGame (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen D.t D.impl).bind fun k =>
    let enc := fun m => do
      let r ← StateT.lift (uniformWord w.seed)
      let x ← pad w m r
      StateT.lift (TDF.eval D.t D.impl k.1 x)
    ROM.runAdversary (params w) A
      (scheme (fun m => decide (m.length=w.msg)) enc (tdfDec w D k.1 k.2) b)
      (encodeTuple [TDF.paramsWord D.t,unary w.msg,unary w.seed,unary w.tag,k.1]) ([],empty)

theorem plus_hop (w : Widths) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPPlusROM.game w D A b) (plusGame w D A b) (A.time*((2:ℝ≥0∞)^w.tag)⁻¹) := by
  apply CloseTo.bind_right
  intro k _
  apply clients
  intro y st
  simp only [tdfDec,StateT.bind,StateT.lift,bind,pure,PMF.bind_bind,PMF.pure_bind]
  apply CloseTo.bind_right; intro x _
  apply CloseTo.bind_right; intro v _
  by_cases e : v=y
  · simp only [e,ite_true]
    simpa using OAEPPlusReject.risk false w x st PMF.pure
  · simp only [e,ite_false]
    exact (CloseTo.refl _).mono zero_le

noncomputable def rsaDec (w : Widths) (n d : ℕ) (c : Word) : ROM.Game (Option Word) := do
  if c.length≠n.size ∨ n≤SAEPPlusRSA.number c then return none
  let x := (SAEPPlusRSA.number c)^d%n
  if 2^SAEPPlusRSA.width w≤x then return none
  OAEPPlusReject.read true true w (SAEPPlusRSA.digits (SAEPPlusRSA.width w) x)

noncomputable def rsaGame (p : RSA.Params) (keys : (RSA.primePairs p.primeBits p.e).Nonempty)
    (m t : ℕ) (A : Machine 3) (b : Bool) :=
  (RSA.modLaw p keys).bind fun pq =>
    let n := pq.1*pq.2
    let w := SAEPPlusRSA.widths n m t
    ROM.runAdversary (params w) A (scheme (fun x => decide (x.length=m))
      (SAEPPlusRSA.enc w n p.e) (rsaDec w n (SAEPPlusRSA.exponent p.e ((pq.1-1)*(pq.2-1)))) b)
      (encodeTuple (RSA.paramsWords p ++ [SAEPPlusRSA.digits n.size n,unary m,unary t])) ([],empty)

theorem rsa_hop (p : RSA.Params) (keys : (RSA.primePairs p.primeBits p.e).Nonempty)
    (m t : ℕ) (A : Machine 3) (b : Bool) :
    CloseTo (SAEPPlusRSA.game p keys m t A b) (rsaGame p keys m t A b)
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  apply CloseTo.bind_right
  intro pq _
  apply clients
  intro c st
  unfold SAEPPlusRSA.dec rsaDec
  split
  · exact (CloseTo.refl _).mono zero_le
  dsimp only
  split
  · exact (CloseTo.refl _).mono zero_le
  · simpa [SAEPPlusRSA.widths] using OAEPPlusReject.risk true
      (SAEPPlusRSA.widths (pq.1*pq.2) m t) _ st PMF.pure

end Foundations.OAEPChecksumGames

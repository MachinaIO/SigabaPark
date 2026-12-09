import Definitions.Def_Foundations_BonehBoyenHybridCosts

/-! The full two-coordinate KDF may use both header elements. A product
challenger runs the supplied graph tester only on matching tickets and
rejects all others independently of the key. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 512
namespace Foundations.BonehBoyen.ProductBound
open SigabaNeo Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot
open scoped ENNReal

noncomputable def stage (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) (A : Machine) :=
  CurveCase.chooseBranch (KDFTicket.ks P H k) (KDFTicket.pred P H k κ E)
    ⟨A,A.cost,le_rfl⟩ (route (KDFTicket.ks P H k) (.literal []))

theorem run (P : CP) (H k : ℕ) (κ r s : F P) (E : Evaluator P.val) (A : Machine)
    (key : Word) (hk : key.length=k) :
    let w := encodeTuple [KDF.paramsWord (SelectiveKDF.params P H k),SelectiveKDF.X P (r,s),key]
    (stage P H k κ E A).M.run w = if s=κ*r then A.run w else PMF.pure [] := by
  let x := P.val.g2 r.val
  let y := P.val.g2 s.val
  let ws := [KDF.paramsWord (SelectiveKDF.params P H k),encodeTuple [x,y],key]
  have hx : x.length=KDFTicket.tw P := SearchWrapper.twistLen ..
  have hy : y.length=KDFTicket.tw P := SearchWrapper.twistLen ..
  have len : ws.map List.length=KDFTicket.ks P H k := by simp [ws,KDFTicket.ks,enc_len,hx,hy,hk]
  have coords : unpack false [KDFTicket.tw P,KDFTicket.tw P] (encodeTuple [x,y])=[x,y] := by
    simpa only [List.map_cons,List.map_nil,hx,hy] using unpack_encode [x,y]
  simp only [unpack,List.cons.injEq,and_true] at coords
  have e : eval id (encodeTuple ws) ws (KDFTicket.args P κ)=KDFGate.input P κ x y := by
    simp [KDFTicket.args,KDFTicket.coordinates,ws,eval_tuple,eval,KDFGate.input,coords.1,coords.2]
  have bit : (KDFTicket.pred P H k κ E).M.run (encodeTuple ws)=PMF.pure [decide (s=κ*r)] := by
    rw [KDFTicket.pred,followed _ _ _ _ ((route_run _ _ _ len).trans (congrArg PMF.pure e)),
      followed _ _ _ _ (KDFGate.run P E κ r s),route_run _ _ [[decide (s=κ*r)]] (by simp)];rfl
  change (stage P H k κ E A).M.run (encodeTuple ws)=_
  rw [stage,CurveCase.run_branch _ _ _ _ ws len _ bit]
  by_cases hit : s=κ*r
  · simp [hit,ws,x,y,SelectiveKDF.X]
  · simp only [hit,decide_false,Bool.false_eq_true,ite_false]
    rw [route_run _ _ _ len];rfl

attribute [local irreducible] stage Machine.run KDF.challenge
set_option maxHeartbeats 90000

private theorem restrict {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (κ : F) (law : F → F → PMF Word) (word : F → F → Word → Word)
    (red test : Word → PMF Word) (ok : ∀ r s t, t∈(law r s).support →
      red (word r s t)=if s=κ*r then test (word r s t) else PMF.pure []) :
    let U := Probability.PMF.uniformOfFintype F
    (U.bind (fun r => U.bind fun s => (law r s).bind fun t => red (word r s t))) [true] =
      (Fintype.card F:ℝ≥0∞)⁻¹ * (U.bind (fun r => (law r (κ*r)).bind fun t => test (word r (κ*r) t))) [true] := by
  classical
  dsimp only
  have inner (r s : F) : ((law r s).bind fun t => red (word r s t)) [true] =
      if s=κ*r then ((law r s).bind fun t => test (word r s t)) [true] else 0 := by
    have eq := RSATDF.MachAssembly.bind_congr_support (law r s) _ _ (ok r s)
    rw [eq];by_cases h : s=κ*r <;> simp [h]
  rw [PMF.bind_apply,PMF.bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_congr;intro r
  rw [PMF.bind_apply]
  simp only [inner,Probability.PMF.uniformOfFintype_apply,mul_ite,mul_zero,tsum_ite_eq']
  simp

private theorem specialize {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (κ : F) (n : ℕ) (card : Fintype.card F=n) (law : F → F → PMF Word) (word : F → F → Word → Word)
    (red test : Word → PMF Word) (ok : ∀ r s t, t∈(law r s).support →
      red (word r s t)=if s=κ*r then test (word r s t) else PMF.pure [])
    (D G : PMF Word)
    (d : D=(Probability.PMF.uniformOfFintype F).bind fun r =>
      (Probability.PMF.uniformOfFintype F).bind fun s => (law r s).map (word r s))
    (g : G=(Probability.PMF.uniformOfFintype F).bind fun r => (law r (κ*r)).map (word r (κ*r))) :
    (D.bind red) [true]=(n:ℝ≥0∞)⁻¹*(G.bind test) [true] := by
  subst D; subst G; subst n
  simpa only [PMF.bind_bind,PMF.bind_map,Function.comp_def] using
    (restrict κ law word red test ok)

theorem mass (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (SelectiveKDF.params P H k) I) (A : Machine) (b : Bool) :
    ((KDF.challenge (SelectiveKDF.params P H k) I b).bind (stage P H k κ E A).M.run) [true] =
      (P.val.q : ℝ≥0∞)⁻¹ * ((KDF.challenge (GraphKDF.params P H k κ) I b).bind A.run) [true] := by
  let law := SelectiveKDF.keyLaw P H k I b
  let word := fun r s key => encodeTuple [KDF.paramsWord (SelectiveKDF.params P H k),SelectiveKDF.X P (r,s),key]
  have ok (r s : F P) (key : Word) (hk : key∈(law r s).support) :
      (stage P H k κ E A).M.run (word r s key)=if s=κ*r then A.run (word r s key) else PMF.pure [] := by
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hk
    apply run P H k κ r s E A key
    cases b with
    | true => exact BitString.length_of_mem_support_uniformList hz
    | false =>
      exact ElGamal.length_of_mem_support_eval wd (Finset.mem_image_of_mem _ (Finset.mem_univ (r,s)))
        (Finset.mem_image_of_mem _ (Finset.mem_univ z)) hz
  exact specialize κ P.val.q (ZMod.card _) law word (stage P H k κ E A).M.run A.run ok
    (KDF.challenge (SelectiveKDF.params P H k) I b) (KDF.challenge (GraphKDF.params P H k κ) I b)
    (SelectiveKDF.challenge P H k I b (KDFGate.public_injective P) (KDFGate.target_injective P))
    (GraphKDF.challenge P H k κ I b)

private theorem rescale (q u x y c t : ℝ) (pos : q≠0) (small : u*(q⁻¹*x-q⁻¹*y)^2≤c) (cost : c≤t) : u*(x-y)^2≤q^2*t := by
  calc
    _ = q^2*(u*(q⁻¹*x-q⁻¹*y)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (small.trans cost) (sq_nonneg q)

private theorem native_prob (p : KDF.Params) (I : Impl KDF.sig) (b : Bool) (A : Machine) :
    KDF.kdfProb p I b A=A.acceptProb (KDF.challenge p I b) := by
  unfold KDF.kdfProb prob Machine.acceptProb
  rw [←PMF.toOuterMeasure_apply_singleton];rfl

private theorem charge (H n c t : ℕ) (x y : ℝ) (pos : (n:ℝ)≠0)
    (small : IndistBits H c ((n:ℝ)⁻¹*x) ((n:ℝ)⁻¹*y)) (bd : c≤t) :
    IndistBits H (n^2*t) x y := by
  unfold IndistBits at small ⊢
  rw [Nat.cast_mul,Nat.cast_pow]
  exact rescale (n:ℝ) ((2:ℝ)^H) x y (c:ℝ) (t:ℝ) pos small (by exact_mod_cast bd)

private theorem transfer (p g : KDF.Params) (n : ℕ) (pos : (n:ℝ)≠0) (I : Impl KDF.sig)
    (secure : KDF.SecureKDF p I) (A : Machine) (B : Stage)
    (law : ∀ b, ((KDF.challenge p I b).bind B.M.run) [true] =
      (n:ℝ≥0∞)⁻¹*((KDF.challenge g I b).bind A.run) [true]) :
    IndistBits p.secBits (n^2*B.bound) (A.acceptProb (KDF.challenge g I false))
      (A.acceptProb (KDF.challenge g I true)) := by
  have conv (x y : ℝ≥0∞) (eqn : x=(n:ℝ≥0∞)⁻¹*y) :
      x.toReal=(n:ℝ)⁻¹*y.toReal := by rw [eqn,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  have e (b : Bool) : KDF.kdfProb p I b B.M = (n:ℝ)⁻¹*A.acceptProb (KDF.challenge g I b) :=
    (native_prob p I b B.M).trans (conv _ _ (law b))
  have h := secure B.M
  rw [e false,e true] at h
  exact charge p.secBits n B.M.cost B.bound _ _ pos h B.cost

theorem bits (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (SelectiveKDF.params P H k) I)
    (secure : KDF.SecureKDF (SelectiveKDF.params P H k) I) (A : Machine) :
    IndistBits H (P.val.q^2*(stage P H k κ E A).bound)
      (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I false))
      (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I true)) := by
  have hq := (prime P).out.pos
  have pos : (P.val.q:ℝ)≠0 := by positivity
  exact transfer (SelectiveKDF.params P H k) (GraphKDF.params P H k κ) P.val.q pos I secure A
    (stage P H k κ E A) (mass P H k κ E I wd A)
end Foundations.BonehBoyen.ProductBound

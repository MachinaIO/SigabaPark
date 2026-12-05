import Definitions.Def_Foundations_WinternitzVerifyU

/-! # Faithful Winternitz signature implementation with a uniform polynomial bound -/
namespace Foundations.WinternitzUniform
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzHonest

noncomputable def impl (p : Params) (k : ℕ) (E : Machine) (he : E.Deterministic)
    (g : Impl IterOneWay.sig) : Impl Signature.sig where
  machine a := if a=Signature.Alg.keyGen then gen p k (g.machine IterOneWay.Alg.eval)
    else if a=Signature.Alg.sign then sign p k E (g.machine IterOneWay.Alg.eval)
    else WinternitzVerifyU.machine p k E (g.machine IterOneWay.Alg.eval)
  deterministic a ha := by
    have h₁ : a≠Signature.Alg.keyGen := by rintro rfl;simp [Signature.sig,Signature.Alg.keyGen] at ha
    have h₂ : a≠Signature.Alg.sign := by rintro rfl;simp [Signature.sig,Signature.Alg.keyGen,Signature.Alg.sign] at ha
    simpa only [h₁,h₂,ite_false] using WinternitzVerifyU.deterministic p k E _ he (g.deterministic IterOneWay.Alg.eval rfl)

theorem laws (p : Params) (k : ℕ) (P : List Bool → List ℕ) (E : Machine)
    (hE : EncoderLaw p P E) (hr : IntoRange p.msgLen p.iters p.chains P) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f)
    (hn : 0<p.len) : IsWinternitzN p P f (impl p k E hE.deterministic g) := by
  refine ⟨?_,?_,?_⟩
  · unfold Signature.keyGen
    rw [Lamport.out2_eq_map _ _ (by simp [Signature.sig])]
    simp only [impl,ite_true,← show sigPw p=Signature.paramsWord (sigParams p) from rfl,
      gen_run p k g f hf hfl hn,PMF.map_comp]
    congr 1;funext xs;simp [Lamport.decodeTuple_two]
  · intro xs hl hw m hm
    unfold Signature.sign
    rw [Glue.out1_eq_map _ _ (by simp [Signature.sig,Signature.Alg.sign,Signature.Alg.keyGen])]
    simp only [impl,Lamport.sign_ne_keyGen,ite_false,ite_true,← show sigPw p=Signature.paramsWord (sigParams p) from rfl,
      sign_run p k P E hE hr g f hf hfl hn xs hl hw m hm,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  · intro xs hl hw m σ hm
    have hy : ∀ y∈xs.map f^[p.iters],y.length=p.len := by
      intro y h;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h;exact iterate_len hfl _ x (hw x hx)
    unfold Signature.verify
    rw [Glue.out1_eq_map _ _ (by simp [Signature.sig,Signature.Alg.verify,Signature.Alg.sign,Signature.Alg.keyGen])]
    simp only [impl,Lamport.verify_ne_keyGen,Lamport.verify_ne_sign,ite_false,
      ← show sigPw p=Signature.paramsWord (sigParams p) from rfl,
      WinternitzVerifyU.machine_run p k P E hE hr g f hf hfl hn _ (by simpa) hy m σ hm,
      PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

theorem lengths (p : Params) (k : ℕ) :
    (owPw p k).length=2*k+2*p.len+2*p.iters+3 ∧ (sigPw p).length=2*p.secBits+4*p.msgLen+4 := by
  constructor
  · simp [owPw,IterOneWay.paramsWord,owParams,encodeTuple_cons,encodeTuple_nil,unary];ring
  · simp [sigPw,Signature.paramsWord,sigParams,PRFMAC.length_two,encFinset,unary,encodeTuple_single];ring

open HashSignU
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem uniform : ∃ K d : ℕ,∀ (p : Params) (k t : ℕ) (E : Machine) (he : E.Deterministic) (g : Impl IterOneWay.sig),
    Signature.cost (impl p k E he g) ≤ K*uniformSize p k t E g^d := by
  apply Exists.intro;apply Exists.intro;intro p k t E he g
  let G := g.machine IterOneWay.Alg.eval
  have heq : Signature.cost (impl p k E he g) =
      (gen p k G).cost+(sign p k E G).cost+(WinternitzVerifyU.machine p k E G).cost := by
    simp only [Signature.cost,impl,ite_true,Lamport.sign_ne_keyGen,ite_false,Lamport.verify_ne_keyGen,Lamport.verify_ne_sign,Machine.cost,G]
    omega
  rw [heq]
  apply (Nat.add_le_add (Nat.add_le_add (gen_cost ..) (sign_cost ..)) (WinternitzVerifyU.cost ..)).trans
  let Z := uniformSize p k t E g
  have hZ : 1≤Z := by dsimp [Z,uniformSize];omega
  have h1 : p.secBits≤1*Z^1 := by simp [Z,uniformSize];omega
  have h2 : p.len≤1*Z^1 := by simp [Z,uniformSize];omega
  have h3 : p.msgLen≤1*Z^1 := by simp [Z,uniformSize];omega
  have h4 : k≤1*Z^1 := by simp [Z,uniformSize];omega
  have h5 : p.chains≤1*Z^1 := by simp [Z,uniformSize];omega
  have h6 : p.iters≤1*Z^1 := by simp [Z,uniformSize];omega
  have h7 : E.cost≤1*Z^1 := by simp [Z,uniformSize];omega
  have h8 : G.cost≤1*Z^1 := by change IterOneWay.cost g≤_;simp [Z,uniformSize];omega
  change _ ≤ _*Z^_
  unfold genFactor signFactor WinternitzVerifyU.factor WinternitzJobs.factor WinternitzJobs.prepCost
    WinternitzJobs.unitCost WinternitzBatch.stepCost WinternitzBatch.cap WinternitzBatch.width
    WinternitzChainU.cap WinternitzChainU.stepCost WinternitzChainU.finCost LamportMap.finCost
    LamportGenU.swapCost carryLen reorderCost gb WinternitzVerifyU.L₁ WinternitzVerifyU.L₂
    WinternitzVerifyU.startCost WinternitzVerifyU.startCount WinternitzComplement.factor
    LamportVerU.endCost LamportVerU.W WinternitzVerifyU.lp signBound prepVBound wordsLen
  simp only [(lengths p k).1,(lengths p k).2]
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

end Foundations.WinternitzUniform

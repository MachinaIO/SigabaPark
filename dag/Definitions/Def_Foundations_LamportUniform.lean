import Definitions.Def_Foundations_LamportGenU
import Definitions.Def_Foundations_LamportVerU

/-! # The uniform Lamport implementation and its one-time security bound -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Foundations.LamportUniform
open SigabaNeo Cslib Turing
open Foundations.Lamport Foundations.GGMHM Foundations.LamportEntryU

noncomputable def impl (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) : Impl Signature.sig where
  machine a := if a=Signature.Alg.keyGen then LamportGenU.machine p k (g.machine IterOneWay.Alg.eval)
    else if a=Signature.Alg.sign then LamportSelect.machine p else LamportVerU.machine p k (g.machine IterOneWay.Alg.eval)
  deterministic a ha := by
    have h1 : a≠Signature.Alg.keyGen := by rintro rfl; simp [Signature.sig,Signature.Alg.keyGen] at ha
    have h2 : a≠Signature.Alg.sign := by rintro rfl; simp [Signature.sig,Signature.Alg.keyGen,Signature.Alg.sign] at ha
    simpa only [h1,h2,ite_false] using LamportVerU.det p k _ (g.deterministic IterOneWay.Alg.eval rfl)

theorem laws (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len) :
    IsLamportN p f (impl p k g) := by
  refine ⟨?_,?_,?_⟩
  · unfold Signature.keyGen
    rw [out2_eq_map _ _ (by simp [Signature.sig])]
    simp only [impl,ite_true,← show sigPw p = Signature.paramsWord (sigParams p) from rfl,
      LamportGenU.machine_run p k g f hf hfl,PMF.map_comp]
    congr 1
    funext xs
    simp [decodeTuple_two]
  · intro xs hl hw m hm
    unfold Signature.sign
    rw [Glue.out1_eq_map _ _ (by simp [Signature.sig,Signature.Alg.sign,Signature.Alg.keyGen])]
    simp only [impl,sign_ne_keyGen,ite_false,ite_true,← show sigPw p=Signature.paramsWord (sigParams p) from rfl,
      LamportSelect.sign_run p xs m hl hw hm,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  · intro xs hl hw m σ hm
    have hy : ∀ y∈xs.map f,y.length=p.len := by
      intro z hz;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz; exact hfl u (hw u hu)
    unfold Signature.verify
    rw [Glue.out1_eq_map _ _ (by simp [Signature.sig, Signature.Alg.verify, Signature.Alg.sign, Signature.Alg.keyGen])]
    simp only [impl,verify_ne_keyGen,verify_ne_sign,ite_false,← show sigPw p=Signature.paramsWord (sigParams p) from rfl,
      LamportVerU.machine_run p k g f hf hfl (xs.map f) m σ (by simpa) hy hm,
      PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

def mapCost (pw : List Bool) (n q l : ℕ) :=
  let N := clock pw n q l
  KM*(N+4*(8*(N+1)+2)+((q+1)+(2*(5*(N+1)+2)+1))+2)^2+
    KL*(N+q+LamportMap.stepCost pw n N+LamportMap.finCost N+1)^8

def genCost (p : Params) (k : ℕ) :=
  let pw := owPw p k
  let n := p.len
  let q := 2*p.msgLen
  500000*LamportGenU.sampleCost pw n q (2*(sigPw p).length+1)*
    (500000*mapCost pw n q (LamportGenU.width n q)*LamportGenU.swapCost (LamportGenU.outCap n q))

def signCost (p : Params) := KM*(signBound p+3*(8*(signBound p+1)+2)+
  (p.msgLen*(6*(2*p.len+1)+6)+1+(5*(p.msgLen*(2*p.len+1))+2))+2)^2

def verCost (p : Params) (k : ℕ) :=
  500000*((KM+6*3^42*65*241)*(3*prepVBound p+6)^2)*
    (500000*LamportVerU.beginCost p k*
      (500000*mapCost (owPw p k) p.len p.msgLen (LamportVerU.W p+1)*LamportVerU.endCost p))

theorem cost_le (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) :
    Signature.cost (impl p k g) ≤ (genCost p k+signCost p+verCost p k)*IterOneWay.cost g^6 := by
  let G := g.machine IterOneWay.Alg.eval
  have hm (q l : ℕ) : (mapper G (owPw p k) p.len q l).cost ≤ mapCost (owPw p k) p.len q l * G.cost^6 :=
    LamportMap.all_cost ..
  let q := 2*p.msgLen
  let pw := owPw p k
  have hg : (LamportGenU.machine p k G).cost ≤ genCost p k*G.cost^6 := by
    have h1 := LamportGenU.sample_cost pw p.len q (2*(sigPw p).length+1)
    have h2 := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000
      (hm q (LamportGenU.width p.len q))) (LamportGenU.swap_cost (LamportGenU.outCap p.len q)))
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2).trans (le_of_eq ?_)
    unfold genCost;ring
  have hv : (LamportVerU.machine p k G).cost ≤ verCost p k*G.cost^6 := by
    have h1 := GlueP.cost_truncMP (prepVBound p)
    have h2 := LamportVerU.begin_cost p k
    have h3 := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000
      (hm p.msgLen (LamportVerU.W p+1))) (LamportVerU.end_cost p))
    have h4 := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 h2) h3)
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h4).trans (le_of_eq ?_)
    unfold verCost;ring
  have hs : (LamportSelect.machine p).cost ≤ signCost p*G.cost^6 :=
    (LamportSelect.cost_le p).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ G.one_le_cost))
  have e : Signature.cost (impl p k g) =
      (LamportGenU.machine p k G).cost + (LamportSelect.machine p).cost+(LamportVerU.machine p k G).cost := by
    simp only [Signature.cost,impl,ite_true,sign_ne_keyGen,ite_false,verify_ne_keyGen,verify_ne_sign,Machine.cost,G]
    omega
  rw [e,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add hg hs) hv

open HashSignU

theorem uniform : ∃ C d : ℕ,∀ p k,genCost p k+signCost p+verCost p k ≤ C*(p.secBits+p.len+p.msgLen+k+1)^d := by
  apply Exists.intro;apply Exists.intro;intro p k
  let Z := p.secBits+p.len+p.msgLen+k+1
  have hZ : 1≤Z := by dsimp [Z];omega
  have h1 : p.secBits≤1*Z^1 := by simp [Z];omega
  have h2 : p.len≤1*Z^1 := by simp [Z];omega
  have h3 : p.msgLen≤1*Z^1 := by simp [Z];omega
  have h4 : k≤1*Z^1 := by simp [Z];omega
  change _ ≤ _*Z^_
  unfold genCost signCost verCost mapCost LamportGenU.sampleCost LamportGenU.swapCost LamportGenU.outCap
    LamportVerU.beginCost LamportVerU.startCount LamportVerU.endCost LamportVerU.entryCount
    LamportMap.stepCost LamportMap.finCost clock cap LamportGenU.width LamportVerU.W prepVBound signBound
  simp only [(LamportUniformR.lengths p k).1,(LamportUniformR.lengths p k).2]
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

theorem computes_exists (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) :
    ∃ f, Computes (owParams k p.len) g f := by
  have h (x : List Bool) : ∃ y, IterOneWay.eval (owParams k p.len) g x=PMF.pure y := by
    obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det _ (g.deterministic IterOneWay.Alg.eval rfl)
      (encodeTuple [owPw p k,x])
    unfold IterOneWay.eval
    rw [Glue.out1_eq_map _ _ (by rfl),← show owPw p k=IterOneWay.paramsWord (owParams k p.len) from rfl,hw,PMF.pure_map]
    exact ⟨_,rfl⟩
  exact ⟨fun x => Classical.choose (h x),fun x _ => Classical.choose_spec (h x)⟩

end Foundations.LamportUniform

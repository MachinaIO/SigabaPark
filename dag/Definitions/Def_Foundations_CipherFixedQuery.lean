import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_ElGamal_Reduction
import Definitions.Def_Foundations_CPACipher
import Definitions.Def_Foundations_SemanticGuess

/-! Fixed-message semantic-security reduction. QFetchU writes the chosen
challenge tuple and passes the reply to the given closed ciphertext test. -/

namespace Foundations.CipherFixedQuery
open SigabaNeo Cslib
def query (m₀ m₁ : List Bool) := encodeTuple [m₀,m₁]
noncomputable def machine (im : Impl Cipher.sig) (m₀ m₁ : List Bool) (D : Machine) :=
  QFetchU.machine (query m₀ m₁) (ElGamalR.TE im) D

theorem exp_law (p : Cipher.Params) (im : Impl Cipher.sig) (m₀ m₁ : List Bool)
    (h₀ : Cipher.IsMsg p m₀) (h₁ : Cipher.IsMsg p m₁) (hl : m₀.length = m₁.length)
    (D : Machine) (b : Bool) :
    Cipher.ssExp p im b (machine im m₀ m₁ D) =
    ((Cipher.cipherLaw p im (if b then m₁ else m₀)).bind D.run).map (fun w => (w,true)) := by
  unfold Cipher.ssExp Cipher.cipherLaw
  rw [PMF.bind_bind,PMF.map_bind]
  congr 1
  funext k
  have ho : Cipher.ssOracle p im b k (Fin.last 0,query m₀ m₁) false =
      (Cipher.enc p im k (if b then m₁ else m₀)).map (fun w => (w,true)) := by
    have hd := CPACipher.decodeArgs_encodeTuple [m₀,m₁]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd] at hd
    simp [Cipher.ssOracle,query,hd,h₀,h₁,hl]
  rw [machine,QFetchU.machine_law _ _ _ _ _ (by
    rw [ho]; intro v hv; obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    exact ElGamalR.length_enc_le p im _ _ c hc),ho,PMF.bind_map,PMF.map_bind]
  congr 1
  funext c
  exact LamportR.runWith_closed .. 

theorem outputs (μ : PMF (List Bool)) (D : Machine) :
    outputsOne ((μ.bind D.run).map fun w => (w,true)) = D.acceptProb μ := by
  unfold outputsOne prob Machine.acceptProb
  rw [PMF.toOuterMeasure_map_apply,← PMF.toOuterMeasure_apply_singleton]
  rfl

def factor (im : Impl Cipher.sig) (L : ℕ) :=
  QFetchU.factor 0 (4*L+2) (ElGamalR.TE im)

theorem pointwise (p : Cipher.Params) (im : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p im)
    (m₀ m₁ : List Bool) (h₀ : Cipher.IsMsg p m₀) (h₁ : Cipher.IsMsg p m₁)
    (hl : m₀.length = m₁.length) (D : Machine) :
    |D.acceptProb (Cipher.cipherLaw p im m₀) - D.acceptProb (Cipher.cipherLaw p im m₁)| ≤
      Real.sqrt ((factor im m₀.length : ℝ)*D.cost/2^p.secBits) := by
  have h := hs (machine im m₀ m₁ D)
  unfold IndistBits at h
  simp only [exp_law p im m₀ m₁ h₀ h₁ hl,outputs,Bool.false_eq_true,ite_false,ite_true] at h
  have len : (query m₀ m₁).length = 4*m₀.length+2 := by
    simp [query,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,Tape.Prog.length_frame,hl]; omega
  have c := QFetchU.machine_cost (query m₀ m₁) (ElGamalR.TE im) D
  rw [len] at c
  apply (le_of_eq (Real.sqrt_sq_eq_abs _).symm).trans
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact h.trans (by exact_mod_cast c)
end Foundations.CipherFixedQuery

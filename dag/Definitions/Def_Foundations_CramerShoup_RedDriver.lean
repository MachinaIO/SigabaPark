import Definitions.Def_Foundations_CramerShoup_RedPublic
import Definitions.Def_Foundations_CramerShoup_RedSeed
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_InputSubmit

/-! # A linear-cost driver for the four reductions

The external inputs of all four reductions have parameter-determined lengths.
One channel submits that input to the initialization routine. A second channel
fetches the public view from the private store before the two-channel adversary
starts. The adversary receives exactly the fetched view, including its length.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

def redViewLen := 2*(pwE C).length + 2*(2*C.pH.keyLen + 8*C.P.width + 5) + 2

theorem redView_length (α : ℕ) (r : CramerShoup.Rest) (hs : r.s.length = C.pH.keyLen) :
    (PKE.view C.p (CramerShoup.pkWord C α r)).length = redViewLen C := by
  simp [PKE.view,CramerShoup.pkWord,redViewLen,pwE,encodeTuple_cons,encodeTuple_nil,length_elt,hs]
  omega

def redKdfLen := 2*(pwK C).length + 2*C.P.width + 2*C.pK.zLen + 3

theorem redKdf_length (β : ℕ) (z : List Bool) (hz : z.length = C.pK.zLen) :
    (encodeTuple [KDF.paramsWord C.pK,C.P.elt β,z]).length = redKdfLen C := by
  simp [redKdfLen,pwK,encodeTuple_cons,encodeTuple_nil,length_elt,hz]; omega

noncomputable def redDriver (N : ℕ) (A : Machine 2) : Machine 4 :=
  InSubmit.submit (QFetchU.machine [] (redViewLen C) A) N

theorem run_redDriver {S : Type} (N : ℕ) (A : Machine 2) (O : Fin 4 × List Bool → StateT S PMF (List Bool))
    (x : List Bool) (hx : x.length = N) (s : S)
    (hv : ∀ a ∈ (O (3,x) s).support, ∀ r ∈ (O (2,[]) a.2).support, r.1.length ≤ redViewLen C) :
    (redDriver C N A).runWith O x s =
      (O (3,x) s).bind fun a => (O (2,[]) a.2).bind fun r =>
        A.runWith (fun q => O (q.1.castSucc.castSucc,q.2)) r.1 r.2 := by
  rw [redDriver,InSubmit.runWith_submit _ _ O x hx]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro a ha
  exact QFetchU.machine_law [] (redViewLen C) (fun q => O (q.1.castSucc,q.2)) A a.2 (hv a ha)

theorem cost_redDriver (N : ℕ) (A : Machine 2) :
    (redDriver C N A).cost ≤ (InSubmit.subFactor N * QFetchU.factor 2 0 (redViewLen C)) * A.cost := by
  rw [Nat.mul_assoc]
  exact (InSubmit.cost_submit_le _ _).trans (Nat.mul_le_mul_left _ (QFetchU.machine_cost _ _ _))

theorem redDriver_uniform :
    ∃ k d : ℕ, ∀ C t N (A : Machine 2), N ≤ Nb C →
      (redDriver C N A).cost ≤ k * X C t ^ d * A.cost := by
  refine ⟨1000000000000000,3,?_⟩
  intro C t N A hN
  have hx := one_le_X C t
  have hn := Nb_le C t
  have hs : redViewLen C ≤ Nb C := by unfold redViewLen Nb Sz; omega
  apply (cost_redDriver C N A).trans
  apply Nat.mul_le_mul_right
  unfold InSubmit.subFactor QFetchU.factor
  have h0 : 2*N+39 ≤ 10000*X C t := by omega
  have h1 : 0+redViewLen C+3 ≤ 10000*X C t := by omega
  have h2 : 7+(0+redViewLen C+3) ≤ 10000*X C t := by omega
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2
  have hx2 : 1 ≤ X C t ^ 2 := Nat.one_le_pow _ _ hx
  have hf : 0+2+3*(0+redViewLen C+3)*(7+(0+redViewLen C+3)) ≤ 300000002*X C t ^ 2 := by nlinarith
  exact (Nat.mul_le_mul h0 hf).trans (by have := Nat.one_le_pow 3 _ hx; nlinarith)

theorem redDriver_inputs (β : ℕ) (z : List Bool) (hz : z.length = C.pK.zLen) :
    3*C.P.width ≤ Nb C ∧ (TCRHash.paramsWord C.pH).length ≤ Nb C ∧
    redKdfLen C ≤ Nb C ∧ (Cipher.paramsWord C.pC).length ≤ Nb C := by
  have h := kdf_input_fits C β z hz
  rw [redKdf_length C β z hz] at h
  change 3*C.P.width ≤ Nb C ∧ (pwH C).length ≤ Nb C ∧ redKdfLen C ≤ Nb C ∧ (pwC C).length ≤ Nb C
  unfold Nb Sz at *; omega

end Foundations.CSM

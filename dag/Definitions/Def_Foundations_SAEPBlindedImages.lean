import Definitions.Def_Foundations_Impl_RSAHashStages
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! Compute the two blinded challenge images from the same ciphertext,
using two modular exponentiations with independently supplied blinders.
The output retains all the inputs for subsequent unblinding. -/
namespace Foundations.SAEPBlindedImages
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires MerkleBounds
noncomputable def power (w E : ℕ) : Stage :=
  ShamirRoot.seq ⟨AccumulatorPower.machine w E,RSATDF.FSI.costF*(w+E+1)^4,AccumulatorPower.cost w E⟩ (unbox w)

def words (w E n y u v e : ℕ) := [toBits w n,toBits w y,toBits w u,toBits w v,toBits E e]
def arg₁ := tuple [.reg 0,.reg 1,.reg 2,.reg 4]
def arg₂ := tuple [.reg 1,.reg 2,.reg 4,.reg 5]
noncomputable def driver (w E : ℕ) :=
  ShamirRoot.seq (save [w,w,w,w,E] arg₁ (power w E))
    (save [w,w,w,w,w,E] arg₂ (power w E))

theorem execution (w E n y u v e : ℕ) (hn : n<2^w) (hy : y<n) (hu : u<n) (hv : v<n) (he : e<2^E) :
    (driver w E).M.run (encodeTuple (words w E n y u v e)) =
      PMF.pure (encodeTuple (toBits w (y*v^e%n)::toBits w (y*u^e%n)::words w E n y u v e)) := by
  have calcPower (r : ℕ) (hr : r<n) : (power w E).M.run
      (AccumulatorPower.input w E n y r e)=PMF.pure (toBits w (y*r^e%n)) := by
    rw [power,followed _ _ _ _ (AccumulatorPower.run_machine w E n y r e hn hy hr he)]
    exact AccumulatorBinding.unbox_run .. 
  have firstRun := save_run [w,w,w,w,E] arg₁ (power w E) (words w E n y u v e)
    (toBits w (y*u^e%n)) (by simp [words]) (by simpa [arg₁,eval_tuple,eval,words,AccumulatorPower.input] using calcPower u hu)
  rw [driver,followed _ _ _ _ firstRun]
  apply save_run _ _ _ _ _ (by simp [words])
  simpa [arg₂,eval_tuple,eval,words,AccumulatorPower.input] using calcPower v hv

theorem ratio_image {n : ℕ} (b c : (ZMod n)ˣ) (e : ℕ) (y : ZMod n) :
    ((c/b : (ZMod n)ˣ) : ZMod n)^e*((b : ZMod n)^e*y)=(c : ZMod n)^e*y := by
  rw [←mul_assoc,←mul_pow,←Units.val_mul,div_mul_cancel]

variable {ι : Type} {z f g : ι → ℕ}
private theorem routeBound (a : Poly z f) (b : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  let steps := (((a.add (const 6)).mul b).add (const 1))
  let states := (((const 60).mul steps).add a).add (const 5)
  let L := a.add (const 1)
  exact ((((((const 2).mul L).add (const 2)).add (steps.mul ((((const 2).mul L).add ((const 2).mul steps)).add (const 5)))).add (((const 2).mul (L.add steps)).add (const 2))).add ((((const 6).mul states).mul (const (3^9))).mul ((const 40).add states)))

private theorem saveBound {ks : ι → List ℕ} {arg : ι → Expr} {act : ι → Stage}
    (a : Poly z (fun i => bytes (ks i))) (b : Poly z (fun i => width (bytes (ks i)) (ks i) (arg i)))
    (c : Poly z (fun i => (act i).bound)) :
    Poly z (fun i => (save (ks i) (arg i) (act i)).bound) := by
  let W := (((const 2).mul b).add (const 1)).add a
  exact ((const 500000).mul (routeBound a W)).mul ((((const 4).mul W).add (const 15921400)).mul c)

theorem uniform : ∃ K d : ℕ,∀ w E : ℕ,(driver w E).M.cost≤K*(w+E+1)^d := by
  let z := fun i : ℕ × ℕ => i.1+i.2
  have w : Poly z Prod.fst := linear (by intro i;dsimp [z];omega)
  have e : Poly z Prod.snd := linear (by intro i;dsimp [z];omega)
  have p : Poly z (fun i => (power i.1 i.2).bound) := by
    change Poly z (fun i => 500000*(RSATDF.FSI.costF*(i.1+i.2+1)^4)*AccumulatorBinding.unboxBound i.1)
    unfold AccumulatorBinding.unboxBound
    with_reducible repeat' first | exact w | exact e | apply const | apply Poly.add | apply Poly.mul | apply Poly.pow
  have cert : Poly z (fun i => (driver i.1 i.2).bound) := by
    unfold driver
    apply Poly.mul
    · apply Poly.mul
      · apply const
      · apply saveBound _ _ p
        all_goals simp only [bytes,arg₁,width,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
          List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
        all_goals with_reducible repeat' first | exact w | exact e | apply const | apply Poly.add | apply Poly.mul
    · apply saveBound _ _ p
      all_goals simp only [bytes,arg₂,width,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      all_goals with_reducible repeat' first | exact w | exact e | apply const | apply Poly.add | apply Poly.mul
  obtain ⟨K,d,bd⟩ := cert
  exact ⟨K,d,fun w E => (driver w E).cost.trans (bd (w,E))⟩
end Foundations.SAEPBlindedImages

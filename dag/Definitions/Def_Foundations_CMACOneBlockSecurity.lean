import Definitions.Def_Foundations_CMACSeedPoint
import Definitions.Def_Foundations_CMACMaskPermutation

/-! # Single-key CMAC for arbitrary adaptive queries of one complete block -/
namespace Foundations.CMACOneBlockSecurity
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
open CMACSeedPoint (patched)

def tag {n : ℕ} (d : Block n → Block n) (g : Block n → Block n) (x : Block n) := g (x + d (g 0))
def test {n : ℕ} (d : Block n → Block n) (a : Tree (Block n) (Block n)) : Tree (Block n) (Block n) :=
  .liftBind 0 fun s => forward (fun x => x+d s) a

theorem trace {n : ℕ} (d : Block n → Block n) (a : Tree (Block n) (Block n)) (g : Block n → Block n) :
    (transcript g (test d a)).1=(transcript (tag d g) a).1 ∧
    (transcript g (test d a)).2.length=(transcript (tag d g) a).2.length+1 := by
  change (transcript g (forward _ a)).1=_ ∧ (0::(transcript g (forward _ a)).2).length=_
  rw [forward_trace]
  simp [Function.comp_def];exact ⟨rfl,rfl⟩

theorem zero_iff {n : ℕ} (x z : Block n) : x+z=0 ↔ x=z := by
  constructor
  · intro eq;funext i;have h := congrFun eq i
    change xor (x i) (z i)=false at h
    cases hx : x i <;> cases hz : z i <;> simp_all
  · rintro rfl;funext i;change xor (x i) (x i)=false;simp

theorem distribution {n : ℕ} (d : Block n → Block n) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let S := Probability.PMF.uniformOfFintype (Block n)
    U.map (tag d) = U.bind (fun f => S.map fun s => patched d s f) := by
  classical
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let S := Probability.PMF.uniformOfFintype (Block n)
  have h (s : Block n) : U.map (fun f => tag d (Function.update f 0 s)) = U.map (patched d s) := by
    let add : Block n ↪ Block n := (Equiv.addRight (d s)).toEmbedding
    have transport := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=Block n) add
    have eq (f : Block n → Block n) : tag d (Function.update f 0 s)=patched d s (f ∘ add) := by
      funext x
      by_cases hx : x=d s
      · simp [tag,patched,hx,(zero_iff (d s) (d s)).2 rfl]
      · simp [tag,patched,hx,Function.update_of_ne ((zero_iff x (d s)).not.mpr hx),add,Function.comp_def]
    calc _ = U.map (fun f => patched d s (f ∘ add)) := congrArg (fun F => U.map F) (funext eq)
         _ = (U.map (fun f => f ∘ add)).map (patched d s) := by rw [PMF.map_comp];rfl
         _ = _ := congrArg (PMF.map (patched d s)) transport
  change U.map _ = U.bind _
  have first := congrArg (PMF.map (tag d)) (Probability.PMF.uniformOfFintype_update (γ:=Block n) (0:Block n))
  calc _ = S.bind (fun s => U.map (fun f => tag d (Function.update f 0 s))) := by
           simpa only [PMF.map_bind,PMF.map_comp,Function.comp_def] using first.symm
       _ = S.bind (fun s => U.map (patched d s)) := congrArg (PMF.bind S) (funext h)
       _ = _ := by simp only [← PMF.bind_pure_comp];exact PMF.bind_comm ..

theorem security (n Q : ℕ) (r : List Bool) (hr : r.length+1=n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let d := CMACMaskPermutation.mask r
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
    (∀ g,(transcript g (test d a)).2.length ≤ Q+1) ∧
      |win (F.map (tag d)) a - win U a| ≤
        |win F (test d a) - win U (test d a)| + (Q:ℝ)/2^n := by
  let d := CMACMaskPermutation.permutation r hr
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
  have eq (H : PMF (Block n → Block n)) : win (H.map (tag d)) a=win H (test d a) := by
    simp only [win,PMF.map_comp,Function.comp_def,(trace d a _).1]
  have point := CMACSeedPoint.point d a Q limit
  dsimp only at point
  have gap : |win (U.map (tag d)) a-win U a| ≤ (Q:ℝ)/2^n := by
    unfold win
    rw [distribution,PMF.map_bind]
    simpa only [PMF.map_comp,Function.comp_def,U] using point
  change (∀ g,(transcript g (test d a)).2.length ≤ Q+1) ∧ |win (F.map (tag d)) a-win U a| ≤ _
  refine ⟨fun g => (trace d a g).2.le.trans (Nat.succ_le_succ (limit _)),?_⟩
  rw [eq F]
  rw [eq U] at gap
  exact (abs_sub_le _ _ _).trans (add_le_add_right gap _)

end Foundations.CMACOneBlockSecurity

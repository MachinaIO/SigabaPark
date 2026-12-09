import Definitions.Def_Foundations_SAEPBlindedImages
import Definitions.Def_Foundations_OAEPPairExtractor

/-! Run a native predictor independently on the two blinded public
instances. Both answers and the original arithmetic context are returned
on the same tape, even for variable-length predictor output. -/
namespace Foundations.SAEPBlindedPredictions
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open GGMHM GlueP ShamirRoot RSAHashStages RSAHashWires MerkleBounds SAEPBlindedImages
noncomputable def reorder (n : ℕ) := parseM [1,2,3] (frmL 41 n [2,1,3]) (n+1) n
theorem swap_run (n : ℕ) (a b c : Word) (h : (encodeTuple [a,b,c]).length≤n) :
    (reorder n).run (encodeTuple [a,b,c])=PMF.pure (encodeTuple [b,a,c]) := by
  have len := h;rw [PRFMAC.length_three] at len
  rw [reorder,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> omega) h]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by simp [ld,updApp];omega)]
  simp [ld,updApp]
theorem swap_cost (n : ℕ) : (reorder n).cost≤KM*(130*(n+1))^2 := by
  apply (cost_parseM_le _ (lf_frmL ..) _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;simp [pcount_frmL];omega

def feed := tuple [tuple [.reg 2,.reg 1],tuple [.reg 2,.reg 0],.input]
def sizes (w E : ℕ) := [w,w,w,w,w,w,E]
noncomputable def args (w E : ℕ) := route (sizes w E) feed
def cap (w E : ℕ) (P : Machine) := 100*(w+E+P.cost+1)
noncomputable def calls (n : ℕ) (P : Machine) :=
  (Carry.onFirst P n).andThenLin ((reorder n).andThenLin (Carry.onFirst P n))
noncomputable def machine (w E : ℕ) (P : Machine) :=
  (driver w E).M.andThenLin ((args w E).M.andThenLin (calls (cap w E P) P))
def input (w n y : ℕ) := encodeTuple [toBits w n,toBits w y]
def ctx (w E n y u v e : ℕ) :=
  encodeTuple (toBits w (y*v^e%n)::toBits w (y*u^e%n)::words w E n y u v e)

theorem law (w E n y u v e : ℕ) (hn : n<2^w) (hy : y<n) (hu : u<n) (hv : v<n) (he : e<2^E)
    (P : Machine) :
    (machine w E P).run (encodeTuple (words w E n y u v e)) =
      (P.run (input w n (y*u^e%n))).bind fun r =>
        (P.run (input w n (y*v^e%n))).map fun s => encodeTuple [s,r,ctx w E n y u v e] := by
  let a := input w n (y*u^e%n)
  let b := input w n (y*v^e%n)
  let c := ctx w E n y u v e
  let N := cap w E P
  have sizes' : (toBits w (y*v^e%n)::toBits w (y*u^e%n)::words w E n y u v e).map List.length=sizes w E := by simp [words,sizes]
  have route : (args w E).M.run c=PMF.pure (encodeTuple [a,b,c]) := by
    apply (route_run _ _ _ sizes').trans
    simp [feed,eval_tuple,eval,input,ctx,a,b,c,words]
  have la : a.length=4*w+2 := by simp [a,input,encodeTuple_cons,encodeTuple_nil];omega
  have lb : b.length=4*w+2 := by simp [b,input,encodeTuple_cons,encodeTuple_nil];omega
  have lc : c.length=12*w+2*E+7 := by simp [c,ctx,words,encodeTuple_cons,encodeTuple_nil];omega
  have len : (encodeTuple [a,b,c]).length≤N := by rw [PRFMAC.length_three,la,lb,lc];dsimp [N,cap];omega
  have carry (x y z : Word) (h : (encodeTuple [x,y,z]).length≤N) :
      (Carry.onFirst P N).run (encodeTuple [x,y,z])=(P.run x).map (fun r => encodeTuple [r,y,z]) := by
    change (Carry.onFirst P N).run (MultiTapeTM.frame x++encodeTuple [y,z])=_
    exact Carry.run_onFirst P N x _ h
  rw [machine,Machine.run_andThenLin,execution w E n y u v e hn hy hu hv he,PMF.pure_bind]
  change ((args w E).M.andThenLin (calls N P)).run c=_
  rw [Machine.run_andThenLin,route,PMF.pure_bind,calls,Machine.run_andThenLin,carry _ _ _ len,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support;intro r hr
  have bound := (ElGamalM.length_le_time_of_mem P a r hr).trans P.time_le_cost
  have l₁ : (encodeTuple [r,b,c]).length≤N := by rw [PRFMAC.length_three,lb,lc];dsimp [N,cap];omega
  have l₂ : (encodeTuple [b,r,c]).length≤N := by rw [PRFMAC.length_three,lb,lc];dsimp [N,cap];omega
  change ((reorder N).andThenLin (Carry.onFirst P N)).run _=_
  rw [Machine.run_andThenLin,swap_run _ _ _ _ l₁,PMF.pure_bind,carry _ _ _ l₂]

variable {ι : Type} {z f g : ι → ℕ}
private theorem routeBound (a : Poly z f) (b : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  let steps := (((a.add (const 6)).mul b).add (const 1))
  let states := (((const 60).mul steps).add a).add (const 5)
  let L := a.add (const 1)
  exact ((((((const 2).mul L).add (const 2)).add (steps.mul ((((const 2).mul L).add ((const 2).mul steps)).add (const 5)))).add (((const 2).mul (L.add steps)).add (const 2))).add ((((const 6).mul states).mul (const (3^9))).mul ((const 40).add states)))

theorem uniform : ∃ K d : ℕ,∀ w E : ℕ,∀ P : Machine,(machine w E P).cost≤K*(w+E+P.cost+1)^d := by
  let z := fun i : ℕ × ℕ × Machine => i.1+i.2.1+i.2.2.cost
  have w : Poly z (fun i => i.1) := linear (by intro i;dsimp [z];omega)
  have e : Poly z (fun i => i.2.1) := linear (by intro i;dsimp [z];omega)
  have p : Poly z (fun i => i.2.2.cost) := linear (by intro i;dsimp [z];omega)
  have N := (MerkleBounds.const 100).mul (((w.add e).add p).add (MerkleBounds.const 1))
  obtain ⟨K,d,bd⟩ := SAEPBlindedImages.uniform
  have dcost := ((MerkleBounds.const K).mul (((w.add e).add (MerkleBounds.const 1)).pow d)).of_le
    (fun i : ℕ × ℕ × Machine => bd i.1 i.2.1)
  have wire : Poly z (fun i => (args i.1 i.2.1).bound) := by
    apply routeBound
    all_goals simp only [bytes,sizes,feed,width,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | exact w | exact e | apply const | apply Poly.add | apply Poly.mul
  have carried : Poly z (fun i => (Carry.onFirst i.2.2 (cap i.1 i.2.1 i.2.2)).cost) :=
    (((((MerkleBounds.const 4).mul N).add (MerkleBounds.const 15921400))).mul p).of_le (fun i => Carry.cost_onFirst_le ..)
  have flip : Poly z (fun i => (reorder (cap i.1 i.2.1 i.2.2)).cost) :=
    ((MerkleBounds.const KM).mul (((MerkleBounds.const 130).mul (N.add (MerkleBounds.const 1))).pow 2)).of_le
      (fun i => swap_cost _)
  have chain (a b : ℕ × ℕ × Machine → Machine) (h : Poly z (fun i => (a i).cost))
      (j : Poly z (fun i => (b i).cost)) : Poly z (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul h).mul j).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  have all : Poly z (fun i => (machine i.1 i.2.1 i.2.2).cost) :=
    chain _ _ dcost (chain _ _ (wire.of_le (fun i => (args i.1 i.2.1).cost))
      (chain _ _ carried (chain _ _ flip carried)))
  obtain ⟨C,d,h⟩ := all
  exact ⟨C,d,fun w E P => h (w,E,P)⟩
end Foundations.SAEPBlindedPredictions

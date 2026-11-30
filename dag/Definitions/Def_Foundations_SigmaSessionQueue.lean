import Definitions.Def_Foundations_SigmaSessionCoupling

/-! # Encoding selected sessions for the one-clock replay machine
The front of the job tape holds the selected sessions in order. The construction
fills unused flags, jobs and result cells with zero bits. -/
namespace Foundations.SigmaSessionQueue
open SigabaNeo Cslib SigmaShares SigmaReplayQueue SigmaReplayLoop SigmaReplayCutoff
open SigmaReplayPrices SigmaSessionCoupling
open scoped ENNReal
def load (B j a : ℕ) (ws : List Wd) : State :=
  ⟨List.replicate ws.length true ++ List.replicate (B-ws.length) false,
   ws.flatten ++ List.replicate ((B-ws.length)*j) false,List.replicate (B*a) false⟩
theorem packed (B j a : ℕ) (ws : List Wd) (cap : ws.length≤B) (wide : ∀ w∈ws,w.length=j) :
    Fits B j a (load B j a ws) ∧ Holds j (load B j a ws).flags (load B j a ws).jobs ws := by
  have len (xs : List Wd) (h : ∀ w∈xs,w.length=j) : xs.flatten.length=xs.length*j := by
    induction xs with
    | nil => simp
    | cons w xs ih => simp [h w (by simp),ih (fun x hx => h x (by simp [hx])),Nat.succ_mul,Nat.add_comm]
  constructor
  · have e := Nat.sub_add_cancel cap
    have eq := congrArg (·*j) e
    simp only [Nat.add_mul] at eq
    simp [Fits,load,len ws wide] <;> omega
  · have aux (xs : List Wd) (k : ℕ) (h : ∀ w∈xs,w.length=j) :
        Holds j (List.replicate xs.length true ++ List.replicate k false)
          (xs.flatten ++ List.replicate (k*j) false) xs := by
      induction xs with
      | nil => cases k <;> simp [Holds,List.replicate_succ]
      | cons w xs ih =>
        have hw := h w (by simp)
        simp only [List.length_cons,List.replicate_succ,List.cons_append,List.flatten_cons,List.append_assoc]
        refine ⟨rfl,?_,?_⟩
        · rw [← hw,List.take_left]
        · simp only [List.drop_succ_cons,List.drop_zero];rw [← hw,List.drop_left,hw];exact ih (fun x hx => h x (by simp [hx]))
    exact aux ws _ wide

theorem sharp {S : Type} (B j a K N : ℕ) (hp : 0<B) (hn : 0<N) (hk : K≤N)
    (R : Machine) (trial : Wd → PMF (Bool × Wd))
    (run : ∀ w,R.run w=(trial w).map (fun p => p.1::p.2))
    (width : ∀ w,∀ p∈(trial w).support,p.2.length=a)
    (D : PMF S) (selected : S → Fin B → Option Wd)
    (wide : ∀ s∈D.support,∀ w∈slots (selected s),w.length=j)
    (proposal : Fin B → PMF Wd) (rate : Wd → ℝ)
    (nonneg : ∀ w,0≤rate w)
    (mass : ∀ i w,(D.map (fun s => selected s i)) (some w)≤proposal i w*ENNReal.ofReal (rate w))
    (hit : ∀ w,rate w-1/(N:ℝ)≤((trial w).map Prod.fst true).toReal) :
    K*mean (D.bind (fun s => (machine B j a K R).run (framed (load B j a (slots (selected s))))))
      (fun w => busy (decode (encodeTuple [w]))) ≤ 2*B := by
  let c := fun w => ENNReal.ofReal (price K N (rate w))
  have prop (w : Wd) := prices K N hk hn (rate w) _ (nonneg w) (hit w)
  have load_ok (s : S) (hs : s∈D.support) := packed B j a (slots (selected s)) (by
    unfold slots;rw [List.length_flatMap]
    calc _ ≤ ((List.ofFn (selected s)).map (fun _ => 1)).sum := by
               apply List.sum_le_sum;intro o ho;cases o <;> simp
         _ = B := by simp [List.sum_ofFn,Function.comp_def]) (wide s hs)
  refine coupled B j a K R hp trial run width D selected _ (fun s h => (load_ok s h).1)
    (fun s h => (load_ok s h).2) c ?_ proposal _ mass ?_
  · intro w
    rcases (prop w).2.2 with high | good
    · exact Or.inl (by simpa [c] using ENNReal.ofReal_le_ofReal high)
    · right
      have e := ENNReal.ofReal_le_ofReal good
      rw [ENNReal.ofReal_one,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))] at e
      exact e
  · intro i w
    simpa only [c,ENNReal.ofReal_mul (nonneg w),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (prop w).2.1
end Foundations.SigmaSessionQueue

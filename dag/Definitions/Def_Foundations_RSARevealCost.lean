import Definitions.Def_Foundations_RSARevealDivisor
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform time-plus-description bound for RSA recovery from a blinder

The bound includes tape routing, gcd, division, factoring-key derivation and
modular exponentiation. Its coefficient and degree are fixed before the RSA
parameters and primality-test bases. -/
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
namespace Foundations.RSARevealCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo MerkleBounds
open RSARevealDivisor ShamirRoot RSAHashStages RSAHashWires RSATDF RSATDF.MachCommon
variable {ι : Type} {z f g : ι → ℕ}

private theorem cut (h : Poly z f) (g : ι → ℕ) : Poly z (fun i => f i-g i) :=
  h.of_le (fun _ => Nat.sub_le ..)
private theorem cap (h : Poly z f) (g : ι → ℕ) : Poly z (fun i => min (f i) (g i)) :=
  h.of_le (fun _ => min_le_left ..)

private theorem routeBound (a : Poly z f) (b : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  let steps := (((a.add (const 6)).mul b).add (const 1))
  let states := (((const 60).mul steps).add a).add (const 5)
  let L := a.add (const 1)
  exact ((((((const 2).mul L).add (const 2)).add (steps.mul ((((const 2).mul L).add ((const 2).mul steps)).add (const 5)))).add (((const 2).mul (L.add steps)).add (const 2))).add ((((const 6).mul states).mul (const (3^9))).mul ((const 40).add states)))

private theorem gcdBound (a : Poly z f) : Poly z (fun i => BezoutInverseMachine.bound (f i)) := by
  let c := ((const 10).mul a).add (const 20)
  let w := (((const 2).mul a).add (const 1)).add c
  let states := ((((const 60).mul c).add (const RSATDF.InvModP.main.size)).add ((const 2).mul a)).add (const 5)
  exact (((((((const 2).mul (((const 2).mul a).add (const 1))).add (const 2)).add (c.mul (((const 2).mul w).add (const 5)))).add ((const (SigabaNeo.Tape.Prog.tbC RSATDF.InvModP.main)).mul ((w.add (const 1)).pow (SigabaNeo.Tape.Prog.tbD RSATDF.InvModP.main)))).add (((const 2).mul w).add (const 2))).add ((((const 6).mul states).mul (const (3^47))).mul ((const 192).add states)))

private theorem quotientBound (a : Poly z f) : Poly z (fun i => ShamirQuotient.bound (f i)) := by
  let c := ((const 13).mul a).add (const 21)
  let w := (((const 2).mul a).add (const 1)).add c
  let states := ((((const 60).mul c).add (const ShamirQuotient.division.size)).add ((const 2).mul a)).add (const 5)
  exact (((((((const 2).mul (((const 2).mul a).add (const 1))).add (const 2)).add (c.mul (((const 2).mul w).add (const 5)))).add ((const (SigabaNeo.Tape.Prog.tbC ShamirQuotient.division)).mul ((w.add (const 1)).pow (SigabaNeo.Tape.Prog.tbD ShamirQuotient.division)))).add (((const 2).mul w).add (const 2))).add ((((const 6).mul states).mul (const (3^47))).mul ((const 192).add states)))

private theorem keyBound (a : Poly z f) (b : Poly z g) :
    Poly z (fun i => RSAHashFactorKey.budget (f i) (g i)) := by
  let inv := (const (2015 + SigabaNeo.Tape.Prog.tbC InvModP.main * 21^SigabaNeo.Tape.Prog.tbD InvModP.main + InvModP.main.size)).mul
    ((b.add (const 1)).pow (SigabaNeo.Tape.Prog.tbD InvModP.main+2))
  let n := ((const 4).mul a).add (const 4)
  let D := ((((((const 2).mul a).add (const 1)).add n).add b).add inv)
  let Y := (((D.add ((const 16).mul a)).add ((const 9).mul b)).add (const 94))
  let S := ((((((((const 60).mul n).add inv).add ((const 60).mul (const 47))).add ((const 60).mul (((const 16).mul a).add ((const 9).mul b)))).add (const 21000)).add ((const 2).mul a)).add (const 5))
  exact (((((((const 2).mul (((const 2).mul a).add (const 1))).add (const 2)).add (n.mul (((const 2).mul D).add (const 5)))).add ((const 20000).mul (Y.pow 3))).add (((const 2).mul Y).add (const 2))).add ((((const 6).mul S).mul (const (3^133))).mul (((const 4).add ((const 4).mul (const 133))).add S)))

private theorem seqBound {a b : ι → Stage} (ha : Poly z (fun i => (a i).bound)) (hb : Poly z (fun i => (b i).bound)) :
    Poly z (fun i => (ShamirRoot.seq (a i) (b i)).bound) := ((const 500000).mul ha).mul hb

private theorem saveBound {ks : ι → List ℕ} {arg : ι → Expr} {act : ι → Stage}
    (a : Poly z (fun i => bytes (ks i))) (b : Poly z (fun i => width (bytes (ks i)) (ks i) (arg i)))
    (c : Poly z (fun i => (act i).bound)) :
    Poly z (fun i => (save (ks i) (arg i) (act i)).bound) := by
  let W := (((const 2).mul b).add (const 1)).add a
  exact ((const 500000).mul (routeBound a W)).mul ((((const 4).mul W).add (const 15921400)).mul c)

theorem polynomial : ∃ C D : ℕ, ∀ (rp : RSA.Params) (bs : Finset ℕ),
    (RSARevealDivisor.machine rp bs).M.cost ≤ C*(rp.primeBits+rp.e.size+1)^D := by
  let z := fun i : RSA.Params × Finset ℕ => i.1.primeBits+i.1.e.size
  have hl : Poly z (fun i => i.1.primeBits) := linear (by intro i; dsimp [z]; omega)
  have he : Poly z (fun i => i.1.e.size) := linear (by intro i; dsimp [z]; omega)
  have hw := (const 2).mul hl
  have hd : Poly z (fun i => dWidth i.1) := hw.add he
  have A : Poly z (fun i => (RSARevealDivisor.machine i.1 i.2).bound) := by
    unfold RSARevealDivisor.machine
    apply seqBound
    · apply saveBound
      · exact ((const 2).mul (hw.add (hw.add (hw.add (const 0))))).add (const 3)
      · exact hw.add hw
      · exact gcdBound hw
    · apply seqBound
      · apply routeBound
        · exact ((const 2).mul ((((const 2).mul hw).add (const 2)).add (hw.add (hw.add (hw.add (const 0)))))).add (const 4)
        · simp only [RSARevealDivisor.frame,tuple,width,layout,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
            List.length_cons,List.length_nil,length_toBits]
          with_reducible repeat' first | exact hw | apply const | apply Poly.add | apply Poly.mul
      · unfold RSAHashFactorBranch.algorithm
        apply seqBound
        · apply saveBound
          · simp only [RSAHashFactorBranch.sizes,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
            with_reducible repeat' first | exact hw | apply const | apply Poly.add | apply Poly.mul
          · exact hw.add (cap hw _)
          · exact quotientBound hw
        · apply seqBound
          · apply saveBound
            · simp only [RSAHashFactorBranch.sizes,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
              with_reducible repeat' first | exact hw | apply const | apply Poly.add | apply Poly.mul
            · exact (cap hl _).add (cap hl _)
            · exact keyBound hl hd
          · apply seqBound
            · apply routeBound
              all_goals simp only [RSAHashFactorBranch.sizes,RSAHashFactorBranch.powerArg,RSAHashFactorBranch.sklen,
                tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
                List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
              all_goals with_reducible repeat' first | exact hd | exact hw | apply const | apply Poly.add | apply Poly.mul | apply cut
            · exact ((const 500000).mul ((const FSI.costF).mul (((hw.add hd).add (const 1)).pow 4))).mul
                ((const (GGMHM.KM + 6*3^42*65*241)).mul ((((const 5).mul hw).add (const 5)).pow 2))
  obtain ⟨C,D,h⟩ := A
  exact ⟨C,D,fun rp bs => (RSARevealDivisor.machine rp bs).cost.trans (h (rp,bs))⟩

end Foundations.RSARevealCost

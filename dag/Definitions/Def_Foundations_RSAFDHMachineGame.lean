import Definitions.Def_Foundations_FDHMachineStrategy
import Definitions.Def_Foundations_RSAFDHSigningCall
import Definitions.Def_Foundations_RSAFDHWordDriver
import Definitions.Def_Foundations_RSAFDHPairedFinite

/-! # Word-level two-channel RSA-FDH forgers in the eager replay game
Signing messages have fixed width. Any public hash coordinates outside the
signing domain are answered by a separate fixed function. An illegal
candidate is encoded as a zero root, whose positive RSA power cannot hit
the nonzero FDH interval. No table is hardwired into a tape machine. -/
namespace Foundations.RSAFDHMachineGame
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM FDHMachineStrategy RevealInversion
abbrev Msg (m : ℕ) := BitString m
variable {n : ℕ} [NeZero n]
def read (m : ℕ) (x : Word) : Option (Msg m) :=
  if x.length=m then some (PRF.wordFun m x) else none
def residue (L : ℕ) (w : Word) : Option (ZMod n) :=
  if w.length=L ∧ val w<n then some (val w : ZMod n) else none
noncomputable def candidate (m L : ℕ) (out : Word) : Option (Msg m × ZMod n) := do
  let [x,w] ← decodeArgs 2 out | none
  return (← read m x,← residue L w)
noncomputable def tagged (m L : ℕ) (out : Word) : Option (Msg m × Bool × ZMod n) := do
  let [x,s] ← decodeArgs 2 out | none
  let [[b],w] ← decodeArgs 2 s | none
  return (← read m x,b,← residue L w)

noncomputable def plain (m w L : ℕ) (other : Word → Word) : Codec (Msg m) (ZMod n) (BitString w) where
  message := read m
  signature z := toBits L z.val
  hash ys x := ((read m x).map fun i => List.ofFn (ys i)).getD (other x)
  candidate x := (candidate m L x).getD (fun _ => false,0)

noncomputable def pair (m w L : ℕ) (hb : 2^w<n) (other : Word → Word) :
    Codec (Msg m) (Bool × ZMod n) (Bool → ZMod n) where
  message := read m
  signature z := encodeTuple [[z.1],toBits L z.2.val]
  hash ys q := (do
    let [[b],x] ← decodeArgs 2 q | none
    let j ← read m x
    return List.ofFn (RSAFDHWordDriver.word w hb (ys j b))).getD (other q)
  candidate x := (tagged m L x).getD (fun _ => false,false,0)

def checked {I X : Type} [DecidableEq I] (accept : I → X → Prop) [∀ j x,Decidable (accept j x)] :
    Option ((I × X) × Transcript I X) → Bool
  | none => false
  | some ((j,x),l) => decide (j∉l.map Prod.fst ∧ accept j x)

theorem native {I X Y : Type} [DecidableEq I] (c : Codec I X Y) (A : Machine 2)
    (input : Word) (ys : I → Y) (v : I → X) (accept : I → X → Prop) [∀ j x,Decidable (accept j x)] :
    (A.runWith (host c ys v) input []).map (fun r => decide ((c.candidate r.1).1∉r.2.map Prod.fst ∧
      accept (c.candidate r.1).1 (c.candidate r.1).2)) =
    (uniformWord A.time).map (fun b => checked accept
      (RevealInversion.run (strategy c A input b) ys (fun j => some (v j)) (A.time+1) [])) := by
  have h := congrArg (PMF.map (checked accept)) (execution c A input ys v)
  simpa [PMF.map_comp,Function.comp_def,checked] using h

theorem traceLen {I X : Type} (v : I → X) (p : Tree I X) (Q : ℕ) (hq : p.IsQueryBounded Q) (l : Transcript I X) :
    (trace v p l).2.length≤Q+l.length := by
  induction p generalizing Q l with
  | pure a => simp [trace]
  | liftBind q k ih =>
    obtain ⟨pos,tail⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    cases Q with
    | zero => contradiction
    | succ Q =>
      have e := ih (v q) Q (tail _) ((q,v q)::l)
      simp only [List.length_cons] at e
      simp only [trace];omega

theorem budget {I X Y : Type} [DecidableEq I] (c : Codec I X Y) (A : Machine 2) (input coins : Word)
    (ys : I → Y) (v : I → X) (j : I) (x : X) (l : Transcript I X)
    (hr : RevealInversion.run (strategy c A input coins) ys (fun i => some (v i)) (A.time+1) []=some ((j,x),l)) :
    (l.map Prod.fst).toFinset.card≤A.time := by
  have hb := bound c ys A input coins
  have eq := follows v ys (strategy c A input coins) (client c ys A input coins) A.time hb []
    (by intro m;simp [strategy])
  rw [hr] at eq
  have e := congrArg (fun z : (I × X) × Transcript I X => z.2.length) (Option.some.inj eq)
  have len := traceLen v _ _ hb []
  exact (List.toFinset_card_le _).trans (by simp at e len ⊢;omega)

theorem zeroInvalid (e w : ℕ) (epos : 0<e) (hb : 2^w<n) (y : BitString w) :
    (0 : ZMod n)^e ≠ ((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w y)).val := by
  rw [zero_pow epos.ne']
  intro h
  have mem := ((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w y)).property
  rw [←h] at mem
  simpa using ((RSARevealRange.membership _ hb _).mp mem).1

open RSAFDHWordDriver RSARevealBounded RSARevealExperiment

/-- At a fixed key, the eager word-machine success law is the coin average of the
ordinary FDH forge event used by the finite-sampling reduction. -/
theorem ordinary (m w L e : ℕ) (hb : 2^w<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input : Word) (hash : Msg m → BitString w) :
    let c := plain (n:=n) m w L other
    let v := ((RSAFDHRangeROM.table w e hb perm).symm hash).val
    (A.runWith (host c hash v) input []).map (fun r =>
      let a := c.candidate r.1
      decide (a.1∉r.2.map Prod.fst ∧ a.2^e=((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w (hash a.1))).val)) =
    (uniformWord A.time).map (fun b => (forge w e hb perm (strategy c A input b) (A.time+1) hash).isSome) := by
  classical
  dsimp only
  let c := plain (n:=n) m w L other
  let v := ((RSAFDHRangeROM.table w e hb perm).symm hash).val
  let accept := fun j (x : ZMod n) => x^e=((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w (hash j))).val
  apply (native c A input hash v accept).trans
  congr 1
  funext b
  unfold forge
  cases hr : RevealInversion.run (strategy c A input b) hash (fun i => some (v i)) (A.time+1) [] with
  | none => simp [checked,c,v] at hr ⊢; rw [hr];simp
  | some a =>
    obtain ⟨⟨j,x⟩,l⟩ := a
    change checked accept (some ((j,x),l)) = _
    change _ = (Option.bind (RevealInversion.run (strategy c A input b) hash (fun i => some (v i)) (A.time+1) []) _).isSome
    rw [hr]
    by_cases hj : j ∈ l.map Prod.fst <;> by_cases hx : accept j x <;> simp_all [checked,accept]

/-- For every fixed coin tape the native two-port client pays a signing-query
factor of at most 2.72 times its clock plus one, including finite sampler error. -/
theorem inversion (m w L p q e T : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (hb : 2^w<n) (width : n≤4*2^w)
    (perm : Function.Bijective (fun x : ZMod n => x^e))
    (other : Word → Word) (A : Machine 2) (input coins : Word) :
    let S := strategy (plain (n:=n) m w L other) A input coins
    (∑ hash, if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0) /
      Fintype.card (Msg m → BitString w) ≤
    2.72*(A.time+1)*((∑ y : ZMod n, finiteSingle A.time e (2^w) T hb (driver w hb S) (A.time+1) y)/n +
      Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  classical
  intro S
  let E := RSAFDHRangeROM.table (I:=Msg m) w e hb perm
  have bound := security p q e A.time (2^w) T hp hq hne hn he hepos hb width (driver w hb S) (A.time+1)
  rw [← E.sum_comp (fun hash => if (forge w e hb perm S (A.time+1) hash).isSome then (1:ℝ) else 0),
    ← Fintype.card_congr E]
  simp only [E,forge_law]
  apply bound
  intro xs i x l hr
  rw [driver_run] at hr
  exact budget _ A input coins _ _ i x l hr


/-- The paired honest-game score is precisely the native fresh forgery
indicator, jointly over the original clock's private random tape. -/
theorem paired (m w L e : ℕ) (hb : 2^w<n) (other : Word → Word) (A : Machine 2) (input : Word)
    (xs : Msg m × Bool → ZMod n) (bits : Msg m → Bool) :
    let c := pair m w L hb other
    let ys := fun j b => xs (j,b)^e
    let v := RSAFDHBranch.signed (fun j b => xs (j,b)) bits
    (A.runWith (host c ys v) input []).map (fun r =>
      let a := c.candidate r.1
      decide (a.1∉r.2.map Prod.fst ∧ a.2.2^e=ys a.1 a.2.1)) =
    (uniformWord A.time).map (fun coins =>
      decide (RSAFDHPairedBound.honest e (strategy c A input coins) (A.time+1) xs bits=1)) := by
  classical
  dsimp only
  let c := pair m w L hb other
  let ys := fun (j : Msg m) (b : Bool) => xs (j,b)^e
  let v := RSAFDHBranch.signed (fun j b => xs (j,b)) bits
  let accept := fun j (z : Bool × ZMod n) => z.2^e=ys j z.1
  apply (native c A input ys v accept).trans
  congr 1
  funext coins
  unfold RSAFDHPairedBound.honest RSAFDHBranch.branch
  change checked accept _ = decide ((∑ j : Msg m, if ((RevealInversion.run (strategy c A input coins) ys
    (fun i => some (v i)) (A.time+1) []).bind _).isSome then 1 else 0) = (1:ℕ))
  cases hr : RevealInversion.run (strategy c A input coins) ys (fun i => some (v i)) (A.time+1) [] with
  | none => simp [checked]
  | some r =>
    obtain ⟨⟨i,b,x⟩,l⟩ := r
    simp only [Option.bind_some,checked]
    by_cases fresh : i ∉ l.map Prod.fst <;> by_cases ok : x^e=ys i b
    all_goals
      rw [Finset.sum_eq_single i]
      · simp_all [accept,ys]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

end Foundations.RSAFDHMachineGame

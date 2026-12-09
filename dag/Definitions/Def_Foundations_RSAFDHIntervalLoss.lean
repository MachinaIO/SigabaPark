import Definitions.Def_Foundations_RSAFDHIntervalGame
import Definitions.Def_Foundations_RSAFDHGeneratedBound
/-! # Prime-averaged native ROM security loss for the ordinary RSA-FDH interval game
The signature side uses all three compiled methods. The right-hand side averages
the finite single-challenge replay over the assumption's prime pairs, the
complementary hash table, and the forger's private coins. -/
namespace Foundations.RSAFDHIntervalLoss
open Classical SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSATDF RSATDF.MachCommon RSARevealKeyGame
open FDHGeneratedKeyGame FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses RSAFDHMachineGame
open RSAFDHWordDriver RSARevealExperiment RSARevealBounded FDHMachineStrategy
noncomputable def avg {α : Type} [Fintype α] (μ : PMF α) (F : α → ℝ) := ∑ x,(μ x).toReal*F x
theorem mono {α : Type} [Fintype α] (μ : PMF α) (F G : α → ℝ) (le : ∀ x,F x≤G x) : avg μ F≤avg μ G :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (le x) ENNReal.toReal_nonneg)
theorem affine {α : Type} [Fintype α] (μ : PMF α) (F : α → ℝ) (C D : ℝ) :
    avg μ (fun x => C*(F x+D))=C*(avg μ F+D) := by
  have norm : ∑ x,(μ x).toReal=1 := by
    have z := μ.tsum_coe
    rw [tsum_fintype] at z
    rw [←ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top μ i),z,ENNReal.toReal_one]
  simp only [avg]
  calc
    _ = ∑ x,(C*((μ x).toReal*F x)+(μ x).toReal*(C*D)) := by apply Finset.sum_congr rfl;intro x _;ring
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,norm];ring
abbrev Outside (h : ROM.Params) (m : ℕ) := (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)
noncomputable def outside (h : ROM.Params) (m : ℕ) : PMF (Outside h m) :=
  Probability.PMF.pi (fun _ => Probability.PMF.uniformOfFintype _)
noncomputable def aux (h : ROM.Params) (m t : ℕ) (F : Outside h m → Word → ℝ) :=
  avg (outside h m) fun o => avg (Probability.PMF.uniformOfFintype (BitString t)) fun b => F o (List.ofFn b)
theorem rangeKey (rp : RSA.Params) (h : ROM.Params) (ha : RSA.Admissible rp)
    (width : h.outLen=2*rp.primeBits-2) (k : Pair rp.primeBits rp.e) : 2^h.outLen < modulus k := by
  rw [width,←(targets_card (by have := ha.1;omega) k).1]
  simpa [targets,RSARevealRange.interval,modulus] using (RSARevealRange.widths (by have := ha.1;omega) k.2).1

theorem success {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] (F : (I → Y) → Bool) :
    prob ((Probability.PMF.pi (fun _ : I => Probability.PMF.uniformOfFintype Y)).map F) (·=true) =
      (∑ x,if F x then (1:ℝ) else 0)/Fintype.card (I → Y) := by
  classical
  rw [prob,PMF.toOuterMeasure_map_apply,Probability.PMF.pi_uniformOfFintype,Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have eq : Finset.univ.filter (fun x => x∈F ⁻¹' {v | v=true})=Finset.univ.filter (fun x => F x=true) := by ext;simp
  rw [eq]
  congr 1
  simp [←Finset.sum_filter]

set_option maxHeartbeats 2000000 in
theorem bounded (c : Gen.Cfg) (tp : TDF.Params) (rp : RSA.Params) (G T Q : ℕ) (fb : ℕ × ℕ)
    (p : Signature.Params) (h : ROM.Params) (m : ℕ) (A : Machine 2) (ha : RSA.Admissible rp)
    (spec : c.Spec rp.primeBits (dWidth rp)) (ok : fb∈RSA.primePairs rp.primeBits rp.e)
    (room : m≤h.maxInput) (lens : p.msgLens={m}) (width : h.outLen=2*rp.primeBits-2)
    (queries : ∀ (k : Pair rp.primeBits rp.e) (o : Outside h m) (b : BitString A.time) ys,
      (client (plain (n:=modulus k) m h.outLen (2*rp.primeBits) (spare m o)) ys A
        (encodeTuple [Signature.paramsWord p,RSA.natWord (2*rp.primeBits) (modulus k)]) (List.ofFn b)).IsQueryBounded Q) :
    letI : Nonempty (Pair rp.primeBits rp.e) := ⟨⟨fb,ok⟩⟩
    let small := rangeKey rp h ha width
    let rate := fun (k : Pair rp.primeBits rp.e) (o : Outside h m) (b : Word) =>
      let S := strategy (plain (n:=modulus k) m h.outLen (2*rp.primeBits) (spare m o)) A
        (encodeTuple [Signature.paramsWord p,RSA.natWord (2*rp.primeBits) (modulus k)]) b
      (∑ y : ZMod (modulus k),finiteSingle Q rp.e (2^h.outLen) T (small k) (driver h.outLen (small k) S) (A.time+1) y)/(modulus k)
    prob (ROMSignature.forgeExp h p (RSAFDHIntervalGame.impl c tp rp G fb p h m) none A) (Signature.Wins p) ≤
      2.72*(Q+1)*(avg (Probability.PMF.uniformOfFintype (Pair rp.primeBits rp.e)) (fun k => aux h m A.time (rate k))+
        Fintype.card (Msg m)*(3/4:ℝ)^T)+2*(primeRate rp)^G := by
  intro small rate
  letI : Nonempty (Pair rp.primeBits rp.e) := ⟨⟨fb,ok⟩⟩
  let K := Probability.PMF.uniformOfFintype (Pair rp.primeBits rp.e)
  let i := RSAFDHIntervalGame.impl c tp rp G fb p h m
  apply (RSAFDHIntervalKeys.transfer c rp G fb ha spec ok h p i rfl none A).trans
  apply add_le_add_left
  have law : RSA.modLaw rp ⟨fb,ok⟩=K.map Subtype.val := (Probability.PMF.uniformOfFintype_finset_map_val _).symm
  rw [law,PMF.bind_map,prob,Probability.PMF.toOuterMeasure_bind_toReal]
  change avg K _≤_
  rw [←affine]
  apply mono
  intro k
  let pk := RSA.natWord (2*rp.primeBits) (modulus k)
  let input := encodeTuple [Signature.paramsWord p,pk]
  have facts := MachAssembly.primePairs_facts k.2
  letI : NeZero (k.val.1*k.val.2) := inferInstanceAs (NeZero (modulus k))
  have cop := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp k.2).1).1).2.2.mul_right
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp k.2).1).2).2.2
  have perm : Function.Bijective (fun x : ZMod (modulus k) => x^rp.e) :=
    (Finite.injective_iff_bijective).mp (Function.LeftInverse.injective
      (ThresholdRSAThreeResidues.key_law k.val.1 k.val.2 rp.e facts.1 facts.2.1 facts.2.2.1 cop rfl).2)
  let g := RSAFDHIntervalKeys.game h p i none A (RSAFDHIntervalKeys.keyPair c rp k.val)
  have indicator : prob g (Signature.Wins p) = prob (g.map (fun z => decide (Signature.Wins p z))) (·=true) := by
    unfold prob;rw [PMF.toOuterMeasure_map_apply];congr 2;ext z;simp
  change prob g (Signature.Wins p)≤_
  rw [indicator]
  have fixed := RSAFDHIntervalGame.fixed c tp rp G fb p h m A ha spec room lens k.val.1 k.val.2 k.2 (small k) perm
  rw [show g.map _=_ from fixed,prob,Probability.PMF.toOuterMeasure_bind_toReal]
  change avg (outside h m) _≤_
  unfold aux
  rw [←affine]
  apply mono
  intro o
  rw [uniformWord,BitString.uniformList,PMF.bind_map,Probability.PMF.toOuterMeasure_bind_toReal]
  change avg (Probability.PMF.uniformOfFintype (BitString A.time)) _≤_
  rw [←affine]
  apply mono
  intro b
  let S := strategy (plain (n:=modulus k) m h.outLen (2*rp.primeBits) (spare m o)) A input (List.ofFn b)
  have range : modulus k≤4*2^h.outLen := by rw [width,←(targets_card (by have := ha.1;omega) k).1];exact (targets_card (by have := ha.1;omega) k).2
  have B := RSAFDHIntervalBudget.inversion m h.outLen (2*rp.primeBits) k.val.1 k.val.2 rp.e T Q
    facts.1 facts.2.1 facts.2.2.1 (show modulus k=k.val.1*k.val.2 from rfl) cop (by have := ha.2.2.1;omega) (small k) range perm (spare m o) A input (List.ofFn b) (queries k o b)
  let F := fun ys => (forge h.outLen rp.e (small k) perm S (A.time+1) ys).isSome
  change prob ((Probability.PMF.pi (fun _ : Msg m => Probability.PMF.uniformOfFintype (BitString h.outLen))).map F) (·=true)≤_
  rw [success]
  dsimp only [F,S,rate,input,pk] at *
  convert B using 1
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro z _
  split_ifs <;> first | rfl | contradiction
  congr 2 <;> apply Subsingleton.elim
end Foundations.RSAFDHIntervalLoss

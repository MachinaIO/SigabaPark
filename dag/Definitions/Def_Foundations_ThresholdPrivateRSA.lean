import Definitions.Def_Foundations_ThresholdRSAResidueTape

/-! Game 22.4 and Exercise 22.9(c). For two of three RSA servers, signed
exponent shares combine to the ordinary RSA signature on a representative
of the requested message. The representative map can be arbitrary. Privacy
here concerns the pub transcript, independently of signature unforgeability. -/
namespace Foundations.ThresholdPrivateRSA
open SigabaNeo SigabaNeo.Lattices.Algo ThresholdRSAThree ThresholdRSAThreeResidues
open ThresholdRSAResidueTape
variable {n : ℕ} [NeZero n]
abbrev Word := List Bool

/-- Both coalitions and messages are selected on each call. Server identifiers
are zero-based unary words; malformed requests have the empty response. -/
noncomputable def oracle (answer : Fin 3 → Fin 3 → Word → PMF Word) :
    Fin 1 × Word → StateT Unit PMF Word := fun z s =>
  match decodeArgs 3 z.2 with
  | some [m,l,r] =>
    if hl : l.length<3 then if hr : r.length<3 then
      if l=unary l.length ∧ r=unary r.length ∧ l.length≠r.length then
        (answer ⟨l.length,hl⟩ ⟨r.length,hr⟩ m).map (fun w => (w,s))
      else PMF.pure ([],s)
    else PMF.pure ([],s) else PMF.pure ([],s)
  | _ => PMF.pure ([],s)

noncomputable def together (rp : RSA.Params) (d : ℕ) (u v : ℤ) (repr : Word → ZMod n)
    (i j : Fin 3) (m : Word) :=
  let w := 2*rp.primeBits
  let c := repr m
  let sk := keys d u v
  (algorithm rp n i j).M.run (input w c.val (respond c (sk i)) (respond c (sk j)))

theorem same (rp : RSA.Params) (p q : ℕ) (hn : n=p*q) (ha : RSA.Admissible rp)
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (u v : ℤ) (repr : Word → ZMod n)
    (i j : Fin 3) (hij : i≠j) (m : Word) :
    together rp (inverseExp p q rp.e) u v repr i j m =
      PMF.pure (toBits (2*rp.primeBits) ((repr m)^(inverseExp p q rp.e)).val) := by
  obtain ⟨hp,hq,hd,_,_⟩ := RSATDF.MachAssembly.primePairs_facts hpq
  have facts := hpq
  simp only [RSA.primePairs,RSA.goodPrimes,Finset.mem_filter,Finset.mem_product] at facts
  have h := (key_law p q rp.e hp hq hd (facts.1.1.2.2.mul_right facts.1.2.2.2) hn).2 (repr m)
  have he : ((repr m)^(inverseExp p q rp.e))^rp.e=repr m := by
    rwa [← pow_mul,Nat.mul_comm,pow_mul]
  simpa only [he,together] using honest rp p q hn ha hpq ((repr m)^(inverseExp p q rp.e)) i j hij u v

theorem oracle_eq (f h : Fin 3 → Fin 3 → Word → PMF Word)
    (he : ∀ i j, i≠j → ∀ m, f i j m=h i j m) : oracle f=oracle h := by
  funext z s
  unfold oracle
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i ht
  rw [he _ _ (fun h => ht.2.2 (congrArg Fin.val h))]

theorem private_run (rp : RSA.Params) (p q : ℕ) (hn : n=p*q) (ha : RSA.Admissible rp)
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (masks : PMF (ℤ × ℤ))
    (repr : Word → ZMod n) (A : Machine 1) (pub : Word) :
    (masks.bind fun uv => A.runWith (oracle (together rp (inverseExp p q rp.e) uv.1 uv.2 repr)) pub ()) =
      A.runWith (oracle (fun _ _ m => PMF.pure (toBits (2*rp.primeBits)
        ((repr m)^(inverseExp p q rp.e)).val))) pub () := by
  have eq (uv : ℤ × ℤ) := oracle_eq _ _ (same rp p q hn ha hpq uv.1 uv.2 repr)
  simp_rw [eq]
  exact PMF.bind_const ..
  
end Foundations.ThresholdPrivateRSA

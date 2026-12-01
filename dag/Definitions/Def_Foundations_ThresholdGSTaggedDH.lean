import Definitions.Def_Foundations_ThresholdGSReduction

/-! A decisional DH game for the tagged decryption interface of §22.5.
The challenge port takes associated data alone. It returns an ephemeral
public key, its authentication tag, and either the DH value or an independent
uniform group element. Opening authenticated elements uses the same AD
blacklist in both worlds. This is an oracle-aided decisional assumption. -/
set_option backward.isDefEq.respectTransparency false
namespace Foundations.ThresholdGSTaggedDH
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
variable {q N : ℕ} [Fact q.Prime] {G M C K D : Type} [CommGroup G] [Fintype G] [DecidableEq D]

abbrev Port (D G : Type) := Sum D (G × G × D)
def Out (G : Type) {D : Type} : Port D G → Type
  | .inl _ => G × G × G
  | .inr _ => Option G

noncomputable def host (g : G) (tag : G → D → G) (a : ZMod q) (random : Bool) :
    (z : Port D G) → StateT (Finset D) PMF (Out G z)
  | .inl d,s => (uniformOfFintype (ZMod q)).bind fun r =>
    let v := power g r
    let w := power (tag v d) r
    (if random then uniformOfFintype G else PMF.pure (power (power g a) r)).map fun z =>
      ((v,w,z),insert d s)
  | .inr (v,w,d),s => PMF.pure ((if d∈s ∨ validTag (q:=q) g tag (v,(),w) d=false then none else some (power v a)),s)

noncomputable def client (c : Cipher G M C K) (bit : Bool) :
    (z : Q M G C D) → ProbOracleComp (Out (D:=D) G) (Repl G C (Option G) z)
  | .inl (m,n,d) => do
    let (v,w,z) ← ProbOracleComp.query (.inl d : Port D G)
    let e ← ProbOracleComp.sample (c.encrypt (c.derive v z) (if bit then n else m))
    pure (v,e,w)
  | .inr ((v,_,w),d) => ProbOracleComp.query (.inr (v,w,d) : Port D G)

abbrev Test (G D : Type) := G → ProbOracleComp (Out (D:=D) G) Bool
noncomputable def experiment (g : G) (tag : G → D → G) (B : Test G D) (random : Bool) :=
  (uniformOfFintype (ZMod q)).bind fun a =>
    (ProbOracleComp.runWith (host g tag a random) (B (power g a)) ∅).map Prod.fst

private theorem realPort (c : Cipher G M C K) (g : G) (tag : G → D → G) (a : ZMod q) (bit : Bool)
    (z : Q M G C D) (s : Finset D) :
    ProbOracleComp.runWith (host g tag a false) (client c bit z) s =
    oracle (q:=q) c tag (validTag (q:=q) g tag) g (power g a) bit none (fun v => some (power v a)) z s := by
  cases z with
  | inr pair => rcases pair with ⟨⟨v,e,w⟩,d⟩; exact ProbOracleComp.runWith_query .. 
  | inl tuple =>
    rcases tuple with ⟨m,n,d⟩
    simp [client,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure,host,oracle,encrypt,ciphertext,ProbComp.eval_bind,ProbComp.eval_pure,
      ProbComp.eval_uniform,ProbComp.eval_map,PMF.map_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    simp only [PMF.map_bind,PMF.map_comp,ProbOracleComp.runWith_pure,Function.comp_def]
    rfl

private theorem idealPort (c : Cipher G M C K) (g : G) (tag : G → D → G) (a : ZMod q)
    (hide : ∀ (v : G) (m n : M), (uniformOfFintype G).bind (fun z => ProbComp.eval (c.encrypt (c.derive v z) m)) =
      (uniformOfFintype G).bind (fun z => ProbComp.eval (c.encrypt (c.derive v z) n)))
    (z : Q M G C D) (s : Finset D) :
    ProbOracleComp.runWith (host g tag a true) (client c false z) s =
    ProbOracleComp.runWith (host g tag a true) (client c true z) s := by
  cases z with
  | inr pair => rcases pair with ⟨⟨v,e,w⟩,d⟩; rfl
  | inl tuple =>
    rcases tuple with ⟨m,n,d⟩
    simp only [client,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure,host,ite_true,Bool.false_eq_true,ite_false,PMF.bind_bind,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext r
    simp only [ProbOracleComp.runWith_sample,PMF.bind_map,Function.comp_def,ProbOracleComp.runWith_pure]
    simpa [PMF.map_bind,PMF.bind_map,PMF.map_comp,Prod.map,Function.comp_def,PMF.bind_pure_comp] using congrArg
      (PMF.map (fun e : C => ((power g r,e,power (tag (power g r) d) r),insert d s))) (hide (power g r) m n)

noncomputable def adversary (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (g : G)
    (c : Cipher G M C K) (A : Adv q L G M C D) (bit : Bool) : Test G D :=
  fun pk => ProbOracleComp.simulate (client c bit) (reduction p L g A pk)

theorem security (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (g : G) (hg : ∀ v : G,v^q=1) (tag : G → D → G) (c : Cipher G M C K) [Fintype K] [Nonempty K]
    (extract : ∀ v : G,(uniformOfFintype G).map (c.derive v)=uniformOfFintype K)
    (payload : ∀ m n : M,(uniformOfFintype K).bind (fun k => ProbComp.eval (c.encrypt k m)) =
      (uniformOfFintype K).bind (fun k => ProbComp.eval (c.encrypt k n)))
    (A : Adv q L G M C D) :
    let R := fun b => ((threshold p L c tag (validTag (q:=q) g tag) g A b).map Prod.fst true).toReal
    let E := fun b r => (experiment (q:=q) g tag (adversary p L g c A b) r true).toReal
    |R false-R true| ≤ |E false false-E false true|+|E true false-E true true| := by
  dsimp only
  have hreal (b : Bool) : experiment (q:=q) g tag (adversary p L g c A b) false =
      (threshold p L c tag (validTag (q:=q) g tag) g A b).map Prod.fst := by
    rw [←reduction_law p L hL c tag _ g hg A b]
    unfold experiment ordinary adversary
    simp only [PMF.map_bind,ProbOracleComp.runWith_simulate]
    change _ = PMF.map Prod.fst ((uniformOfFintype (ZMod q)).bind _)
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext a
    rw [show (fun z => ProbOracleComp.runWith (host g tag a false) (client c b z)) = _ from
      funext (fun z => funext (realPort c g tag a b z))]
  have ideal : experiment (q:=q) g tag (adversary p L g c A false) true =
      experiment (q:=q) g tag (adversary p L g c A true) true := by
    unfold experiment adversary
    congr 1
    funext a
    simp only [ProbOracleComp.runWith_simulate]
    congr 2
    funext z s
    apply idealPort
    intro v m n
    have H := payload m n
    rw [←extract v,PMF.bind_map,PMF.bind_map] at H
    exact H
  rw [←hreal false,←hreal true,ideal,abs_sub_comm (experiment (q:=q) g tag (adversary p L g c A true) false true).toReal]
  exact abs_sub_le _ _ _

end Foundations.ThresholdGSTaggedDH

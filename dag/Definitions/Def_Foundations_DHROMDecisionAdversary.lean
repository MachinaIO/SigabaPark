import Definitions.Def_Foundations_SigncryptionAEPortCost
import Definitions.Def_Foundations_DHROMChallengeInversion

/-! # Native adversaries for the interactive DH challenges in the ROM reductions
The challenger supplies both public group elements on the input tape.
External channels execute its actual secret-exponent decision tests.
Auxiliary transition machines share a private serialized store. -/
namespace Foundations.DHROMDecisionAdversary
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM SigncryptionAEPorts CSM MRoutine
variable {n k : ℕ}
noncomputable def machine (route : Fin n → Option (Fin k)) (M : Fin n → Machine)
    (S L : ℕ) (A : Machine n) (initial : Word) :=
  let B := A.time+S+L+1
  let H := ports route M B A.time L
  InlineFwd.fwdMachine (m:=42+mTapes (pad M B)) H A initial (∑ j,(H j).time) L

theorem run {U : Type} (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (D : Step n)
    (O : Fin k × Word → StateT U PMF Word) (S L : ℕ) (A : Machine n) (input initial : Word) (u : U)
    (hi : initial.length≤S) (real : Realizes route M D A.time S) (bounded : Bound D A.time S L)
    (capO : ∀ q v,∀ r∈(O q v).support,r.1.length≤L) :
    (machine route M S L A initial).runWith O input u =
    (A.runWith (joint route D O) input (initial,u)).map (fun z => (z.1,z.2.2)) := by
  let B := A.time+S+L+1
  let H := ports route M B A.time L
  rw [machine,InlineFwd.runWith_fwdMachine H A initial _ L O (id : Word → Word) (fun st => st.length≤S) (joint route D O)
    (fun j => Finset.single_le_sum (fun a _ => Nat.zero_le ((H a).time)) (Finset.mem_univ j))
    (fun j q st hq hs => physical route M D O A.time S L real bounded capO j q st hq hs)
    (by
      intro j q st v hq hs r hr
      unfold joint at hr
      split at hr
      · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact ⟨hs,capO _ _ w hw⟩
      · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        obtain ⟨a,b⟩ := bounded j q st hq hs w hw;exact ⟨b,a⟩)
    initial hi rfl]

noncomputable def decision (G : GroupDesc) (e : Fin k → ℕ) (q : Fin k × Word) (u : Unit) :=
  PMF.pure (test G (e q.1) q.2,u)

theorem actual (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (route : Fin n → Option (Fin k))
    (M : Fin n → Machine) (D : Step n) (S L : ℕ) (A : Machine n) (init : Word)
    (hi : init.length≤S) (hl : 1≤L) (real : Realizes route M D A.time S) (bounded : Bound D A.time S L) :
    challenge G e (machine route M S L A init) =
      G.expLaw.bind fun a => G.expLaw.bind fun b =>
        (A.runWith (joint route D (decision G (e a b))) (encodeTuple [G.elt a,G.elt b]) (init,())).map
          (fun r => (r.1,shared G a b)) := by
  unfold challenge
  apply congrArg (PMF.bind _)
  funext a
  apply congrArg (PMF.bind _)
  funext b
  rw [show (fun (q : Fin k × Word) (s : Unit) => PMF.pure (test G (e a b q.1) q.2,s))=decision G (e a b) from rfl,
    run route M D _ S L A _ init () hi real bounded]
  · change ((PMF.map _ _).bind _) = _
    rw [PMF.bind_map]
    rfl
  intro q u r hr
  rw [decision,PMF.mem_support_pure_iff] at hr
  subst r
  unfold test
  split <;> simp [encBit] <;> omega

theorem cost (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (S L : ℕ)
    (A : Machine n) (init : Word) :
    let Y := SigncryptionAEPortCost.scale M A.time S L
    let coeff := 3^45+(n+1)*1000000+init.length
    (machine route M S L A init).cost ≤ HashSignS.factK n k coeff*((n+1)*Y)^20*A.cost :=
  (InlineFwd.cost_fwdMachine_le _ A init _ _).trans
    (Nat.mul_le_mul_right _ (SigncryptionAEPortCost.factor route M S L A init))
end Foundations.DHROMDecisionAdversary

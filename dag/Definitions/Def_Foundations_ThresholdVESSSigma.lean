import Definitions.Def_Foundations_ThresholdVESSBitPlan
import CslibFrontier.Probability.Product

/-! A common-challenge interactive proof for the whole VESS proposal. The
simulator takes only the board, public keys, recipient points and challenge.
Two accepting responses at distinct challenges imply that every honest
recipient decrypts a Feldman-consistent scalar. -/
namespace Foundations.ThresholdVESSSigma
open Cslib.Probability.PMF SigmaCompose ElGamalStatementSigma ThresholdVESSBitPlan
variable {q N k d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
variable (g : G) (pk : Fin N → G) (x : Fin N → ZMod q) (T : Board G N k d)
abbrev BV (G : Type) (q : ℕ) := ElGamalBitCoins.View G q
abbrev LV (G : Type) (q : ℕ) := (G × G) × ZMod q
abbrev Transcript (G : Type) (q N d : ℕ) := (Fin N × Fin d → BV G q) × (Fin N → LV G q)

noncomputable def simulate (c : ZMod q) : PMF (Transcript G q N d) := do
  let bit ← pi (fun j : Fin N × Fin d => (bitP g (Function.Embedding.refl (ZMod q))).sim
    (choices g (bitStatement pk T j.1 j.2)) c)
  let proof ← pi (fun i => (cp g (Function.Embedding.refl (ZMod q))).sim (link pk x T i) c)
  return (bit,proof)

noncomputable def honest (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (c : ZMod q) : PMF (Transcript G q N d) := do
  let bit ← pi (fun j : Fin N × Fin d => (bitP g (Function.Embedding.refl (ZMod q))).view
    (witness (bits d (ThresholdFeldmanSharing.share a (x j.1)).val j.2) (r j.1 j.2))
    (choices g (bitStatement pk (plan g pk x a r) j.1 j.2)) c)
  let proof ← pi (fun i => (cp g (Function.Embedding.refl (ZMod q))).view (fold d (r i))
    (link pk x (plan g pk x a r) i) c)
  return (bit,proof)

theorem simulation (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (c : ZMod q) (hw : q≤2^d) :
    simulate g pk x (plan g pk x a r) c=honest g pk x a r c := by
  unfold simulate honest
  congr 1
  · apply congrArg pi;funext j
    apply (bit_laws g _).2.2
    exact (planned g pk x a r hw j.1).1 j.2
  · funext b
    congr 1
    apply congrArg pi; funext i
    exact (cp_laws g _).2.2 _ _ (planned g pk x a r hw i).2 c

def accepts (c : ZMod q) (v : Transcript G q N d) :=
  (∀ i j,(bitP g (Function.Embedding.refl (ZMod q))).accept (choices g (bitStatement pk T i j))
    (v.1 (i,j)).1 c (v.1 (i,j)).2) ∧
  ∀ i,(cp g (Function.Embedding.refl (ZMod q))).accept (link pk x T i) (v.2 i).1 c (v.2 i).2

def readBits (sk : ZMod q) (i : Fin N) := fold d (fun j =>
  digit (q:=q) (decide ((T.ciphertext i j).2-sk • (T.ciphertext i j).1=g)))

theorem consistency (c e : ZMod q) (hc : c≠e) (v w : Transcript G q N d)
    (bitsAgree : ∀ j,(v.1 j).1=(w.1 j).1) (linksAgree : ∀ i,(v.2 i).1=(w.2 i).1)
    (hv : accepts g pk x T c v) (hw : accepts g pk x T e w) (hg : g≠0)
    (i : Fin N) (sk : ZMod q) (key : pk i=sk • g) :
    readBits g T sk i • g=expected T.commitment (x i) := by
  let cs := T.ciphertext i
  have one (j : Fin d) : digit (q:=q) (decide ((cs j).2-sk • (cs j).1=g)) • g=(cs j).2-sk • (cs j).1 := by
    let P := bitP g (Function.Embedding.refl (ZMod q))
    have hb := hw.1 i j
    rw [←bitsAgree (i,j)] at hb
    have h := (bit_laws g _).1 _ _ _ _ _ _ hc (hv.1 i j) hb
    obtain ⟨r,b,hr,hs⟩ := (bit_relation g (Function.Embedding.refl (ZMod q)) _).mp ⟨_,h⟩
    change r • g=(cs j).1 at hr
    change r • pk i+(if b then g else 0)=(cs j).2 at hs
    rw [←hs,←hr,key,smul_smul,smul_smul,mul_comm r sk]
    cases b <;> simp [digit,hg,Ne.symm hg]
  have h2 := hw.2 i
  rw [←linksAgree i] at h2
  obtain ⟨ha,hb⟩ := (cp_laws g (Function.Embedding.refl (ZMod q))).1 _ _ _ _ _ _ hc (hv.2 i) h2
  let R := (cp g (Function.Embedding.refl (ZMod q))).extract (link pk x T i) (v.2 i).1 c (v.2 i).2 e (w.2 i).2
  change R • g=fold d (fun j => (cs j).1) at ha
  change R • pk i=fold d (fun j => (cs j).2)-expected T.commitment (x i) at hb
  have sc : sk • fold d (fun j => (cs j).1)=R • pk i := by rw [←ha,key,smul_smul,smul_smul,mul_comm]
  have hsum : fold d (fun j => (cs j).2)=readBits g T sk i • g+sk • fold d (fun j => (cs j).1) := by
    let f := fun j => digit (q:=q) (decide ((cs j).2-sk • (cs j).1=g))
    have h1 : fold d (fun j => f j • g)=fold d f • g :=
      fold_linear (LinearMap.toSpanSingleton (ZMod q) G g).toAddMonoidHom d f
    have h3 : fold d (fun j => sk • (cs j).1)=sk • fold d (fun j => (cs j).1) :=
      fold_linear (DistribSMul.toAddMonoidHom G sk) d _
    change _=fold d f • g+_
    rw [←h1,←h3,←fold_add]
    apply congrArg (fold d);funext j
    change (cs j).2=_ • g+sk • (cs j).1
    rw [one];abel
  rw [hsum,sc] at hb
  have cancel := eq_sub_iff_add_eq.mp hb
  rw [add_comm (readBits g T sk i • g)] at cancel
  exact (add_left_cancel cancel).symm

end Foundations.ThresholdVESSSigma

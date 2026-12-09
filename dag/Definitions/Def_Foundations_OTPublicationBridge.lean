import Definitions.Def_Foundations_OTPublicationMachine
import Definitions.Def_Foundations_PRFOutputBlocksReduction

/-! Boneh–Shoup §11.6.4. Replace the real PRF's item keys by independent
uniform blocks in the published ciphertext database. The adversary can see
the keys at any fixed disclosed indices; all encryptions run on the same
compiled randomized machine with independent coins. -/
namespace Foundations.OTPublication
open SigabaNeo Cslib PRFOutputBlocks
noncomputable def keyTable (r : PRF.Params) (F : Impl PRF.sig) {t : ℕ}
    (e : Fin t ↪ (Fin r.inLen → Bool)) :=
  (uniformWord r.keyLen).bind fun k => collect r (PRF.eval r F k) (points e)

noncomputable def distribution (p : Cipher.Params) (I : Impl AE.sig) (items : List (ℕ × W))
    (indices : List ℕ) (table : PMF W) :=
  table.bind fun flat => (encryptions p I flat items).map fun cs => encodeTuple (keys flat p.keyLen indices++cs)

theorem decision (p : Cipher.Params) (I : Impl AE.sig) (items : List (ℕ × W)) (indices : List ℕ)
    (A : Machine) (q : PRG.Params) (L : ℕ) (table : PMF W) (ht : ∀ x∈table.support, x.length≤q.outLen)
    (hm : ∀ a∈items, a.2.length≤L) :
    (machine p I (work p (PRG.paramsWord q) q.outLen L) items indices A).acceptProb (table.map (PRG.challengeWord q)) =
    A.acceptProb (distribution p I items indices table) := by
  unfold Machine.acceptProb distribution
  rw [PMF.bind_map,PMF.bind_bind]
  congr 2
  apply Probability.PMF.bind_congr_on_support
  intro flat hf
  rw [PMF.bind_map]
  exact realization _ _ _ _ _ _ _ _ _ (ht flat hf) hm

theorem bridge (s : ℕ) (r : PRF.Params) (F : Impl PRF.sig) {t : ℕ} (e : Fin t ↪ (Fin r.inLen → Bool))
    (hf : PRF.WellFormed r F) (hs : PRF.Secure r F) (gate : 2^s*Reduction.factor s r t e≤2^r.secBits)
    (p : Cipher.Params) (I : Impl AE.sig) (items : List (ℕ × W)) (indices : List ℕ) (A : Machine)
    (J L : ℕ) (hi : ∀ a∈items, a.1 ≤ J ∧ a.2.length≤L) (hj : ∀ j∈indices, j≤J) :
    IndistBits s (budget p I (work p (PRG.paramsWord (params s r t)) (t*r.outLen) L)
      J L items.length indices.length A)
      (A.acceptProb (distribution p I items indices (keyTable r F e)))
      (A.acceptProb (distribution p I items indices (uniformWord (t*r.outLen)))) := by
  let q := params s r t
  let M := machine p I (work p (PRG.paramsWord q) q.outLen L) items indices A
  have h := Reduction.secure s r F t e hf hs gate M
  have hgen := Generator.wellFormed s r F t e hf
  have hlen (x : W) (hx : x ∈ (keyTable r F e).support) : x.length≤q.outLen := by
    obtain ⟨k,hk,hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
    have hk' := BitString.length_of_mem_support_uniformList hk
    rw [← Generator.run_generator s r F t e k hk'] at hx
    exact (hgen k hk' x hx).le
  have hr : PRG.realInstance q (Generator.impl s r F t e) = (keyTable r F e).map (PRG.challengeWord q) := by
    rw [Generator.real_instance]
    simp [generated,keyTable,PMF.map_bind,q]
  rw [hr,PRG.idealInstance] at h
  have hm := fun a ha => (hi a ha).2
  change IndistBits s M.cost ((machine ..).acceptProb _) ((machine ..).acceptProb _) at h
  rw [decision _ _ _ _ _ q L _ hlen hm,decision _ _ _ _ _ q L _ (fun x hx =>
    (BitString.length_of_mem_support_uniformList hx).le) hm] at h
  exact h.trans (by exact_mod_cast machine_cost p I _ J L items indices A hi hj)

end Foundations.OTPublication

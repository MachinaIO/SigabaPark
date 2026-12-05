import Definitions.Def_Foundations_OTPublicationTape
import Definitions.Def_Foundations_AdaptiveOTIdealFunction

/-! §11.6.4. Run all item encryptions using a single re-entrant AE machine.
Its queue also carries the keys for every designated disclosed position.
The postprocessor sees the framed keys followed by the ordered ciphertexts. -/
namespace Foundations.OTPublication
open SigabaNeo Cslib Turing RevocationTree
open RevocationTree.SenderPrep (arg slice)

def jobs (items : List (ℕ × W)) := items.map fun a => (a.1,some a.2)
def reveals (indices : List ℕ) : List Op := indices.map (·,none)
def args (pw flat : W) (w : ℕ) (items : List (ℕ × W)) :=
  items.map fun a => arg pw (slice flat w a.1) a.2
def keys (flat : W) (w : ℕ) (indices : List ℕ) := indices.map (slice flat w)
noncomputable def encM (I : Impl AE.sig) := Call.single (I.machine AE.Alg.enc)
noncomputable def cap (N : ℕ) (I : Impl AE.sig) := N+(encM I).time

noncomputable def machine (p : Cipher.Params) (I : Impl AE.sig) (N : ℕ) (items : List (ℕ × W))
    (indices : List ℕ) (A : Machine) :=
  (prepare (Cipher.paramsWord p) p.keyLen N (jobs items++reveals indices)).andThenLin
    (Batch.machine (encM I) A (cap N I) items.length indices.length)

noncomputable def encryptions (p : Cipher.Params) (I : Impl AE.sig) (flat : W) :
    List (ℕ × W) → PMF (List W)
  | [] => PMF.pure []
  | (j,m)::xs => (AE.enc p I (slice flat p.keyLen j) m).bind fun c =>
    (encryptions p I flat xs).map (c :: ·)

theorem calls (p : Cipher.Params) (I : Impl AE.sig) (flat : W) (items : List (ℕ × W)) :
    Batch.allCalls (encM I) (args (Cipher.paramsWord p) flat p.keyLen items) = encryptions p I flat items := by
  induction items with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,m⟩ := a
    simp only [args,List.map_cons,Batch.allCalls,encryptions] at *
    rw [ih,encM,Call.single_run,AE.enc,Glue.out1_eq_map _ _ rfl]
    rfl

def work (p : Cipher.Params) (pp : W) (n L : ℕ) :=
  8*((Cipher.paramsWord p).length+pp.length+n+p.keyLen+L+2)

theorem realization (p : Cipher.Params) (I : Impl AE.sig) (pp flat : W) (n L : ℕ)
    (items : List (ℕ × W)) (indices : List ℕ) (A : Machine) (hf : flat.length≤n)
    (hm : ∀ a ∈ items, a.2.length≤L) :
    (machine p I (work p pp n L) items indices A).run (encodeTuple [pp,flat]) =
    (encryptions p I flat items).bind fun cs => A.run (encodeTuple (keys flat p.keyLen indices++cs)) := by
  let N := work p pp n L
  let ops := jobs items++reveals indices
  let f := request (Cipher.paramsWord p) flat p.keyLen
  have map_eq : ops.map f = args (Cipher.paramsWord p) flat p.keyLen items++keys flat p.keyLen indices := by
    simp [ops,jobs,reveals,f,request,args,keys,List.map_map,Function.comp_def]
  have hlen (a : Op) (ha : a ∈ ops) : (f a).length ≤ N := by
    rcases List.mem_append.mp ha with hi|hi
    · obtain ⟨⟨j,m⟩,hh,rfl⟩ := List.mem_map.mp hi
      have h := hm _ hh
      have hs : (slice flat p.keyLen j).length≤p.keyLen := List.length_take_le ..
      simp [f,request,arg,ElGamalR.length_encodeTuple,N,work] at *
      omega
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact (List.length_take_le ..).trans (by unfold N work;omega)
  have hh := Batch.run_machine (encM I) A (cap N I) (args (Cipher.paramsWord p) flat p.keyLen items)
    (keys flat p.keyLen indices) (Nat.le_add_left ..) (by
      rw [← map_eq]
      intro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact (hlen a ha).trans (Nat.le_add_right ..))
  simp only [args,keys,List.length_map] at hh
  rw [machine,Machine.run_andThenLin,prepare_run _ _ _ _ _ _ (by simp [ElGamalR.length_encodeTuple,N,work];omega) hlen,PMF.pure_bind,map_eq]
  exact hh.trans (by rw [← calls];rfl)

noncomputable def budget (p : Cipher.Params) (I : Impl AE.sig) (N J L a b : ℕ) (A : Machine) :=
  let F := cap N I
  let C := Batch.capacity F (a+b)
  500000*(GGMHM.KM*(20*N+(a+b)*unitBound (Cipher.paramsWord p) p.keyLen N J L+12)^2)*
    (MLoop.loopC (Batch.rotate C) A C a*(Call.singleCost (I.machine AE.Alg.enc).cost)^6)

theorem machine_cost (p : Cipher.Params) (I : Impl AE.sig) (N J L : ℕ)
    (items : List (ℕ × W)) (indices : List ℕ) (A : Machine)
    (hi : ∀ a ∈ items, a.1 ≤ J ∧ a.2.length≤L) (hj : ∀ j ∈ indices, j≤J) :
    (machine p I N items indices A).cost ≤ budget p I N J L items.length indices.length A := by
  have h := prepare_cost (Cipher.paramsWord p) p.keyLen N J L (jobs items++reveals indices) (by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨a,hh,rfl⟩ := List.mem_map.mp h;exact hi a hh
    · obtain ⟨j,hj',rfl⟩ := List.mem_map.mp h;exact ⟨hj j hj',Nat.zero_le _⟩)
  simp only [List.length_append,jobs,reveals,List.length_map] at h
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
  apply (Batch.machine_cost ..).trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (Call.single_cost _) _

end Foundations.OTPublication

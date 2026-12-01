import Definitions.Def_Foundations_DHROMDecisionHash

/-! # Removing the independent ROM from interactive DH hardness assumptions
Every clocked adversary with one extra public hash channel gives an explicit
machine for the original interactive challenge, with zero probability loss
and uniform time-plus-description overhead. -/
namespace Foundations.DHROMDecisionCost
open SigabaNeo SigabaNeo.Inline Cslib ROM DLog DHSigncryptionROM ROMKDF CacheEncoding
open DHROMDecisionHash MerkleBounds

structure Args (k : ℕ) where
  h : ROM.Params
  A : Machine (k+1)
def width {k : ℕ} (u : Args k) := u.h.maxInput+u.h.outLen+u.A.cost

set_option maxHeartbeats 1100000 in
theorem cost (k : ℕ) : ∃ K d : ℕ,∀ u : Args k,(native u.h u.A).cost≤K*(width u+1)^d := by
  let W := @width k
  have c (i : ℕ) : Poly W (fun _ => i) := MerkleBounds.const i
  have m : Poly W (fun u => u.h.maxInput) := linear (by intro u;dsimp [W,width];omega)
  have l : Poly W (fun u => u.h.outLen) := linear (by intro u;dsimp [W,width];omega)
  have a : Poly W (fun u => u.A.cost) := linear (by intro u;dsimp [W,width];omega)
  have t := a.of_le (fun u => (show u.A.time≤u.A.cost by unfold Machine.cost;omega))
  have eb := (((c 2).mul m).add ((c 2).mul l)).add (c 6)
  have cache := (c 2).mul (t.mul (((c 2).mul eb).add (c 1)))
  have log := (c 2).mul (t.mul (((c 2).mul t).add (c 1)))
  have s : Poly W (fun u => space u.h u.A.time) := (((cache.add log).add ((c 2).mul t)).add (c 3))
  have b : Poly W (fun u => room u.h u.A.time u.A.time) :=
    (c 100).mul (((((s.add t).add m).add l).add t).add (c 2))
  have raw : Poly W (fun u => (HashHandler.machine u.h u.A.time u.A.time).cost) := by
    have parse := b.add ((c 2).mul (((c 8).mul b).add (c 2)))
    have work := ((parse.add ((c 3).mul l)).add ((c 300).mul (b.add (c 1)))).add m
    have rs := t.mul (((c 32).mul eb).add (c 25))
    exact ((c GGMHM.KM).mul (((work.add rs).add (c 83)).pow 2)).of_le
      (fun u => HashHandler.cost u.h u.A.time u.A.time)
  have sw : Poly W (fun u => swapWidth u.h u.A.time) := (((c 2).mul s).add ((c 2).mul t)).add (c 3)
  have swap : Poly W (fun u => (LamportGenU.swapM (swapWidth u.h u.A.time)).cost) := by
    have triple := ((c 2).mul (((c 5).mul sw).add (c 2))).add (c 1)
    have pair := sw.add ((c 2).mul (((c 8).mul sw).add (c 2)))
    exact ((c GGMHM.KM).mul (((pair.add triple).add (c 2)).pow 2)).of_le
      (fun u => LamportGenU.swap_cost _)
  have localCost : Poly W (fun u => (localM u.h u.A.time).cost) :=
    (((c 500000).mul swap).mul raw).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  let args (u : Args k) : SigncryptionAEPortCost.Args (k+1) k :=
    ⟨route,fun _ => localM u.h u.A.time,space u.h u.A.time,u.h.outLen+1,u.A,[],enc u.A.time empty⟩
  have init := s.of_le (fun u => size u.h u.A.time u.A.time empty (BoundedHost.initial ..))
  have charged : Poly W (fun u => SigncryptionAEPortCost.width (args u)+1) := by
    simp only [SigncryptionAEPortCost.width,args,List.length_nil,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have left := (((a.add s).add (l.add (c 1))).add (c 0)).add init
    exact (left.add ((c (k+1)).mul localCost)).add (c 1)
  obtain ⟨K,d,p⟩ := SigncryptionAEPortCost.polynomial (k+1) k
  apply ((c K).mul (charged.pow d)).of_le
  intro u
  apply le_trans _ (p (args u))
  apply (DHROMDecisionAdversary.cost route (fun _ => localM u.h u.A.time) (space u.h u.A.time)
    (u.h.outLen+1) u.A (enc u.A.time empty)).trans
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0<fixFactor ([]:Word).length))

theorem receiver : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (sec : ℕ),ICDH G sec →
    ∀ A : Machine 2,WinBits sec (K*(h.maxInput+h.outLen+A.cost+1)^d)
      (prob (experiment h G (fun _ b _ => b) A) (fun r => r.1=r.2)) := by
  obtain ⟨K,d,p⟩ := cost 1
  refine ⟨K,d,?_⟩
  intro h G sec hard A
  rw [←game]
  exact (hard (native h A)).trans (by exact_mod_cast p ⟨h,A⟩)

theorem both : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (sec : ℕ),I2CDH G sec →
    ∀ A : Machine 3,WinBits sec (K*(h.maxInput+h.outLen+A.cost+1)^d)
      (prob (experiment h G (fun a b j => if j=0 then a else b) A) (fun r => r.1=r.2)) := by
  obtain ⟨K,d,p⟩ := cost 2
  refine ⟨K,d,?_⟩
  intro h G sec hard A
  rw [←game]
  exact (hard (native h A)).trans (by exact_mod_cast p ⟨h,A⟩)
end Foundations.DHROMDecisionCost

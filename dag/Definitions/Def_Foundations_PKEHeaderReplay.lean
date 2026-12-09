import Definitions.Def_Foundations_PKEHeaderBoundedAdmission
import Definitions.Def_Foundations_PKE_HybridMappedPhases

/-! Replay classification for authenticated headers. The exact pair takes
precedence over ciphertext-only membership, including when several log entries
have the same ciphertext. Two bounded scans share the six working registers. -/
namespace Foundations.PKE.HeaderReplay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing AuthenticatedHeader HybridRelay

def entry (v : List Bool × List Bool) := encodeTuple [v.1,v.2]
def pairLog (L : Log) := encodeTuple (L.map entry)
def cipherLog (L : Log) := encodeTuple (L.map Prod.fst)
def classOf (L : Log) (c d : List Bool) : List Bool :=
  if (c,d)∈L then [] else if c∈L.map Prod.fst then [false] else [true]

theorem entry_inj : Function.Injective entry := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h' := congrArg (decodeTuple 2) h
  change decodeTuple ([a,b].length) (encodeTuple [a,b]) =
    decodeTuple ([c,d].length) (encodeTuple [c,d]) at h'
  rw [decodeTuple_encodeTuple,decodeTuple_encodeTuple] at h'
  simpa using h'

abbrev ix := localReg (show 6≤35 by decide)
def check (W n : ℕ) : Prog 42 :=
  .prim (.copy (ix 0) 0) ⨾ .prim (.copy (ix 1) 1) ⨾ .prim (.clear (ix 5)) ⨾
  Prog.map ix (lookup W n) ⨾ .ifBit (ix 4) (.prim (.clear 4))
    (.prim (.copy (ix 0) 2) ⨾ .prim (.copy (ix 1) 3) ⨾ .prim (.clear (ix 5)) ⨾
     Prog.map ix (lookup W n) ⨾ .prim (.clear 4) ⨾
     .ifBit (ix 4) (.prim (.cons 4 false)) (.prim (.cons 4 true)))

private theorem outside (W n : ℕ) (s : Store 42) (j : Fin 42) (hj : j.val < 7) :
    (Prog.map ix (lookup W n)).run s j = s j := by
  rw [run_map (localReg_inj _),Function.extend_apply']
  rintro ⟨i,hi⟩
  have h := congrArg Fin.val hi
  simp only [ix,localReg] at h
  omega

theorem law (W n : ℕ) (L : Log) (c d : List Bool) (s : Store 42) (hn : L.length≤n)
    (hW : ∀ z∈L,(entry z).length<W ∧ z.1.length<W)
    (h0 : s 0=pairLog L) (h1 : s 1=entry (c,d)) (h2 : s 2=cipherLog L) (h3 : s 3=c) :
    (check W n).run s 4 = classOf L c d := by
  let init (a b : Fin 42) (v : Store 42) := Function.update (Function.update
    (Function.update v (ix 0) (v a)) (ix 1) (v b)) (ix 5) []
  let t := (Prog.map ix (lookup W n)).run (init 0 1 s)
  have hh := mapped_read (f := ix) (localReg_inj _) (lookup W n) (init 0 1 s) (4:Fin 6)
  rw [lookup_result W n (L.map entry) _ (by simpa using hn)
    (by intro a ha; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha; exact (hW z hz).1) (by simp [init,Function.comp_def,ix,localReg,h0,pairLog])
    (by simp [init])] at hh
  have mem : entry (c,d) ∈ L.map entry ↔ (c,d)∈L := List.mem_map_of_injective entry_inj
  have read1 : ((init 0 1 s) ∘ ix) 1 = entry (c,d) := by
    change Function.update _ (ix 5) [] (ix 1) = _
    rw [Function.update_of_ne (by decide : ix 1≠ix 5),Function.update_self,h1]
  simp only [read1,mem] at hh
  have ht : t (ix 4) = if (c,d)∈L then [true] else [] := by
    exact hh
  have ta (j : Fin 42) (hj : j.val<7) : t j=s j := by
    rw [show t j=_ from outside W n (init 0 1 s) j hj]
    have hj0 : j≠ix 0 := by intro h;subst j;exact (by decide : ¬ _ ) hj
    have hj1 : j≠ix 1 := by intro h;subst j;exact (by decide : ¬ _ ) hj
    have hj5 : j≠ix 5 := by intro h;subst j;exact (by decide : ¬ _ ) hj
    simp [init,hj0,hj1,hj5]
  let u := (Prog.map ix (lookup W n)).run (init 2 3 t)
  have hu := mapped_read (f := ix) (localReg_inj _) (lookup W n) (init 2 3 t) (4:Fin 6)
  rw [lookup_result W n (L.map Prod.fst) _ (by simpa using hn)
    (by intro a ha; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha; exact (hW z hz).2)
    (by simp [init,Function.comp_def,ix,localReg,ta 2 (by decide),h2,cipherLog])
    (by simp [init])] at hu
  have read3 : ((init 2 3 t) ∘ ix) 1 = c := by
    change Function.update _ (ix 5) [] (ix 1) = _
    rw [Function.update_of_ne (by decide : ix 1≠ix 5),Function.update_self,ta 3 (by decide),h3]
  rw [read3] at hu
  have hc : u (ix 4) = if c∈L.map Prod.fst then [true] else [] := by
    exact hu
  simp only [check,run_seq,run_prim,Prim.apply,run_ifBit]
  change ((if hd (t (ix 4)) then _ else _) : Store 42) 4 = _
  by_cases a : (c,d)∈L
  · simp [ht,a,classOf,hd]
  · rw [if_neg (show ¬ hd (t (ix 4)) = true by rw [ht,if_neg a]; decide)]
    change ((if hd ((Function.update u 4 []) (ix 4)) then _ else _) : Store 42) 4 = _
    have test : Function.update u 4 [] (ix 4) = u (ix 4) := Function.update_of_ne (by decide) ..
    by_cases b : c∈L.map Prod.fst
    · rw [if_pos (by rw [test,hc,if_pos b];decide)]
      simp [classOf,a,b]
    · rw [if_neg (by rw [test,hc,if_neg b];decide)]
      simp [classOf,a,b]

theorem count (W n : ℕ) : pcount (check W n) ≤ 2*(n*(8*W+8)+4)+16 := by
  simp [check,pcount,mapped_count,lookup,scan_count];omega

end Foundations.PKE.HeaderReplay

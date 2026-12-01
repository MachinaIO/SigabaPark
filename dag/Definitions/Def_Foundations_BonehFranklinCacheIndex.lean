import Definitions.Def_Foundations_BLSCacheEncoding
import Definitions.Def_Foundations_GlueP_Bounded

/-! Decide whether the next new identity has the reserved first-lookup index
by consuming exactly that many frames of the private cache. Neither identity
widths nor a counter supplied by the adversary are used. -/
namespace Foundations.BonehFranklin.CacheIndex
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM
def bit (b : Bool) : Prog 42 := NumberKit.emitW 41 [b]
def scan (E : ℕ) : ℕ → Prog 42
  | 0 => .ifBlank 0 (bit true) (bit false)
  | n+1 => .ifBlank 0 (bit false) (rdN 1 0 39 E ⨾ scan E n)

theorem flags (E n : ℕ) : (scan E n).LoopFree ∧ (scan E n).CoinFree := by
  induction n with
  | zero => exact ⟨⟨DHM.lf_emitW ..,DHM.lf_emitW ..⟩,rfl⟩
  | succ n ih =>
    refine ⟨⟨DHM.lf_emitW ..,lf_rdN ..,ih.1⟩,?_⟩
    exact EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (cf_rdN ..) ih.2)

theorem state (E n : ℕ) (xs : List (List Bool)) (s : Store 42) (input : s 0=encodeTuple xs)
    (temp : s 39=[]) (out : s 41=[]) (bound : ∀ x∈xs,x.length<E) :
    run (scan E n) s 41=[decide (xs.length=n)] := by
  induction n generalizing s xs with
  | zero => cases xs <;> simp [scan,run_ifBlank,input,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame,
      bit,NumberKit.run_emitW,out]
  | succ n ih =>
    cases xs with
    | nil => simp [scan,run_ifBlank,input,encodeTuple_nil,bit,NumberKit.run_emitW,out]
    | cons x xs =>
      rw [scan,run_ifBlank,if_neg (by simp [input,encodeTuple_cons,MultiTapeTM.frame]),run_seq,
        run_rdN (by decide) (by decide) (by decide) x (encodeTuple xs) E s (input.trans (encodeTuple_cons ..)) temp (bound _ (by simp))]
      simpa only [List.length_cons,Nat.succ.injEq] using
        ih xs _ (by simp) (by simp [Function.update_apply,temp]) (by simp [Function.update_apply,out])
          (fun y hy => bound y (by simp [hy]))

noncomputable def machine (E n B : ℕ) := GlueP.boundedM (scan E n) B
theorem run_cache (E n B : ℕ) (s : GGM.VTable) (bound : ∀ e∈s,GGMHM.EntOK E e)
    (len : (Cascade.RedLookup.tableWord s).length≤B) :
    (machine E n B).run (Cascade.RedLookup.tableWord s) = PMF.pure [decide (s.length=n)] := by
  rw [machine,GlueP.run_boundedM _ (flags E n).1 (flags E n).2,List.take_of_length_le (len.trans (Nat.le_succ B))]
  apply congrArg PMF.pure
  simpa only [List.length_map] using state E n (s.map GGM.encE) _ (by simp [inputStore,Cascade.RedLookup.tableWord])
    (by simp [inputStore]) (by simp [inputStore]) (by intro x hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx; exact bound e he)

theorem count (E n : ℕ) : pcount (scan E n)≤(n+1)*(8*E+20) := by
  induction n with
  | zero => simp only [scan,bit,pcount,DHM.pcount_emitW,List.length_cons,List.length_nil];omega
  | succ n ih =>
    simp only [scan,bit,pcount,DHM.pcount_emitW,pcount_rdN,List.length_cons,List.length_nil]
    nlinarith

theorem cost (E n B : ℕ) :
    (machine E n B).cost≤(GGMHM.KM+6*3^42*65*241)*(B+(n+1)*(8*E+20)+2)^2 := by
  apply (GlueP.cost_boundedM_le _ (flags E n).1 _).trans
  gcongr
  exact count E n
end Foundations.BonehFranklin.CacheIndex

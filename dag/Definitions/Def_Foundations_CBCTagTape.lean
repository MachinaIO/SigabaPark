import Definitions.Def_Foundations_CBC_ChainCostP

/-! # Native CBC-MAC chaining from the zero IV
The round program is shared with CBC encryption. The finalizer returns the
current chaining value, including zero on the empty input. -/
namespace Foundations.CBCTagTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM CBC CBCI CBCChain
open MerkleDamgard.MDL (stepK stepK_eq)

noncomputable def finish (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  parseM fields (frmL 41 B [3]) B B

theorem finish_run (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ)
    (k v a : List Bool) (hk : k.length=q.keyLen) (hv : v.length=q.blockLen)
    (ha : a.length ≤ (L+1)*q.blockLen) :
    (finish p q L).run (state e q k v [] a) = PMF.pure (encodeTuple [v]) := by
  have h := state_len e p q L k v [] a hk hv (by simp) ha
  obtain ⟨hr,hp,_,hkey,hb,hA,hL⟩ := component_bounds p q L
  let xs := [encodeTuple [pwB q,k,query e q.blockLen v []],k,v,[],a]
  have hu : ∀ w ∈ xs,w.length < cap p q L := by
    intro w hw
    have := LamportTapeHandler.component_le xs w hw
    have h' : (encodeTuple xs).length ≤ cap p q L := h
    simp only [xs,List.mem_cons,List.mem_nil_iff,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> simp [cap,query,PRFMAC.length_three] <;> omega
  change (parseM fields (frmL 41 (cap p q L) [3]) (cap p q L) (cap p q L)).run (encodeTuple xs) = _
  rw [run_parseM fields (by unfold fields Reserved;decide) (frmL 41 _ [3]) (lf_frmL ..) (cf_frmL ..) _ _ xs rfl hu h]
  congr 1
  rw [run_frmL 41 _ [3] _ (by decide) (by decide) (by
    intro i hi;simp at hi;subst i;simp [fields,ld,updApp,cap,xs];omega)]
  simp [fields,ld,updApp,xs]


def digest (f : List Bool → List Bool) (v : List Bool) (xs : List (List Bool)) :=
  xs.foldl (fun st x => f (OTP.xorWord x st)) v

noncomputable def roundsM (p : Cipher.Params) (q : BlockCipher.Params) (L t : ℕ) (G : Machine) :=
  MLoop.loopMachine G (stepM true p q L) (finish p q L) (cap p q L) t

set_option maxHeartbeats 600000 in
theorem rounds_law (p : Cipher.Params) (q : BlockCipher.Params) (L t : ℕ) (k : List Bool)
    (hk : k.length=q.keyLen) (G : Machine) (f : List Bool → List Bool)
    (hf : 0<q.blockLen → ∀ x : List Bool,x.length=q.blockLen →
      G.run (encodeTuple [pwB q,k,x]) = PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen)
    (hn : 0<t → 0<q.blockLen) (d : Data) (hd : Good q.blockLen L d) (ht : d.todo.length≤t) :
    (roundsM p q L t G).run (word true q k d) =
      PMF.pure (encodeTuple [digest f d.prev d.todo]) := by
  let S := stepK G (stepM true p q L)
  let Inv := fun j z => j≤t ∧ ∃ d' : Data,Good q.blockLen L d' ∧ z=word true q k d'
  have Hround : ∀ j z, Inv (j+1) z → ∃ u rest,z=MultiTapeTM.frame u++rest ∧
      (G.run u).bind (fun y => (stepM true p q L).run (MultiTapeTM.frame y++rest))=S z := by
    rintro j _ ⟨_,d',_,rfl⟩
    exact ⟨_,_,encodeTuple_cons ..,(stepK_eq ..).symm⟩
  have Hnext : ∀ j z,Inv (j+1) z → ∀ y ∈ (S z).support,Inv j y := by
    rintro j _ ⟨hj,d',hg,rfl⟩ y hy
    have hn' := hn (by omega)
    rw [show S _ = _ from round_step true p q L k hk hn' G f (hf hn') d' hg,PMF.mem_support_pure_iff] at hy
    exact ⟨by omega,_,good_next true _ _ f (fun x hx => (hf hn' x hx).2) d' hg,hy⟩
  have hh : (word true q k d).length ≤ cap p q L := state_len true p q L _ _ _ _ hk hd.1
    (by rw [length_flatten_of _ _ hd.2.2.1]; exact Nat.mul_le_mul_right _ hd.2.1)
    (by have := hd.2.2.2;omega)
  rw [roundsM,MLoop.run_loopMachine S Inv Hround Hnext _ _ _ ⟨le_rfl,d,hd,rfl⟩ hh]
  have go : ∀ j, j≤t → ∀ d' : Data,Good q.blockLen L d' → d'.todo.length≤j →
      (Iterate.kpow S j (word true q k d')).bind (finish p q L).run =
        PMF.pure (encodeTuple [digest f d'.prev d'.todo]) := by
    intro j;induction j with
    | zero =>
      rintro _ ⟨v,xs,a⟩ hg hj
      obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by exact Nat.eq_zero_of_le_zero hj)
      simp only [Iterate.kpow,PMF.pure_bind,word,List.flatten_nil,digest]
      exact finish_run true p q L _ _ _ hk hg.1 (by simpa using hg.2.2.2)
    | succ j ih =>
      intro hj d' hg ht'
      have hn' := hn (by omega)
      have hs := round_step true p q L k hk hn' G f (hf hn') d' hg
      change (((S (word true q k d')).bind _).bind _)=_
      rw [show S _ = _ from hs,PMF.pure_bind,ih (by omega) _ (good_next true _ _ f (fun x hx => (hf hn' x hx).2) d' hg) (by
        obtain ⟨v,_|⟨x,xs⟩,a⟩ := d' <;> simpa [advance] using ht' <;> omega)]
      cases d' with
      | mk v xs acc => cases xs <;> rfl
  exact go t le_rfl d hd ht

end Foundations.CBCTagTape

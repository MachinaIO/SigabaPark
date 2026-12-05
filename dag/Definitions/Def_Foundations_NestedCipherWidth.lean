import Definitions.Def_Foundations_NestedCipherTransfer

/-! Discharge the hidden-layer legality condition from a cipher-level
fixed-width invariant. A chain may have any number of inner encryptions. -/
namespace Foundations.NestedCipherTransfer
open SigabaNeo CipherPredictions

theorem layers_width (p : Cipher.Params) (I : Impl Cipher.sig) (L : ℕ)
    (step : ∀ (k m : Word), k.length=p.keyLen → m.length=L → ∀ c∈(Cipher.enc p I k m).support, c.length=L)
    (ks : List Word) (keys : ∀ k∈ks, k.length=p.keyLen) (m : Word) (hm : m.length=L) :
    ∀ c∈(layers p I ks m).support, c.length=L := by
  induction ks generalizing m with
  | nil => simpa [layers] using hm
  | cons k ks ih =>
    intro c hc
    rw [layers,PMF.mem_support_bind_iff] at hc
    obtain ⟨y,hy,hc⟩ := hc
    exact ih (fun x hx => keys x (by simp [hx])) y (step _ _ (keys k (by simp)) hm _ hy) c hc

theorem fixed_width (p : Cipher.Params) (I : Impl Cipher.sig) (hs : Cipher.SemanticallySecure p I)
    (A : Machine) (μ : PMF Round) (U n L : ℕ) (legal : L∈p.msgLens)
    (step : ∀ (k m : Word), k.length=p.keyLen → m.length=L → ∀ c∈(Cipher.enc p I k m).support, c.length=L)
    (views : ∀ r∈μ.support, (disclosure r).length≤U ∧ r.outer.length≤n ∧
      (∀ k∈r.inner++r.outer, k.length=p.keyLen) ∧ r.left.length=L ∧ r.right.length=L) :
    |(game p I A μ false [true]).toReal-(game p I A μ true [true]).toReal| ≤ error p I U n L A := by
  apply transfer p I hs
  constructor
  · exact fun r hr => (views r hr).1
  · exact fun r hr => (views r hr).2.1
  · exact fun r hr k hk => (views r hr).2.2.1 k (List.mem_append_right _ hk)
  · intro r hr x hx y hy
    obtain ⟨_,_,keys,hl,hr'⟩ := views r hr
    have key : ∀ k∈r.inner, k.length=p.keyLen := fun k hk => keys k (List.mem_append_left _ hk)
    have ax := layers_width p I L step r.inner key r.left hl x hx
    have ay := layers_width p I L step r.inner key r.right hr' y hy
    exact ⟨by simpa [Cipher.IsMsg,HasLen,ax] using legal,by simpa [Cipher.IsMsg,HasLen,ay] using legal,
      ax.trans ay.symm,ax.le⟩

end Foundations.NestedCipherTransfer

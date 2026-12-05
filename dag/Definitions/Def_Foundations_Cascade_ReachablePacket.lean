import Definitions.Def_Foundations_Cascade_ContextTape

/-! # Bounds on both persistent cascade tables after each packet

New accepted queries pay for growth of the node table using the public history
length. Malformed queries, repeated queries and exhausted clocks preserve the
same bounds. The indices are sampled once and carried unchanged.
-/
namespace Foundations.Cascade.ReachablePacket
open SigabaNeo Cslib NMAC LazyChildren LazySim PrivateState ForwardPacket
open CacheLookup CacheGrowth NodeDispatch BoundedDispatch

def Good (p : PrefixFreePRF.Params) (T I : ℕ) (ctx : Context) :=
  ctx.1.1≤p.maxBlocks ∧ ctx.1.2≤I ∧ Cap.Good p T ctx.2.1 ∧
    NodesOK p.maxBlocks p.blockLen p.outLen ctx.2.1.length ctx.2.2 ∧ validKeys p.outLen ctx.2.2

def Inv (p : PrefixFreePRF.Params) (T I : ℕ) : Private → Prop
  | none => True
  | some ctx => Good p T I ctx

theorem nodes_mono {ell n k t T : ℕ} {ts : Nodes} (ht : t≤T)
    (hs : NodesOK ell n k t ts) : NodesOK ell n k T ts := by
  obtain ⟨hl,he⟩ := hs
  refine ⟨hl.trans ht,?_⟩
  rintro ⟨x,c⟩ hm
  obtain ⟨hk,hc⟩ := he (x,c) hm
  refine ⟨hk,?_⟩
  cases c with
  | inl tbl => exact ⟨hc.1.trans ht,hc.2⟩
  | inr o => cases o <;> exact hc

theorem length_good {p T I ctx} (h : Good p T I ctx) :
    (ContextTape.code T ctx).length ≤ ContextTape.bound p T I :=
  (Nat.le_succ _).trans (ContextTape.code_length _ _ _ _ h.1 h.2.1 h.2.2.1
    (nodes_mono h.2.2.1.1 h.2.2.2.1))

theorem length_inv {p T I st} (h : Inv p T I st) :
    (ContextTape.persistent T st).length ≤ ContextTape.bound p T I := by
  cases st with
  | none => exact Nat.zero_le _
  | some ctx => exact length_good h

theorem sample_bound (cap t : ℕ) (w : Word) (h : w∈((LevelSample.machine cap t).run []).support) :
    w.length≤cap := by
  rw [LevelSample.run_machine] at h
  obtain ⟨i,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  simp [unary]

theorem start_good {p : PrefixFreePRF.Params} {T t1 t2 : ℕ} {st : Private}
    (h : Inv p T (2^t2) st) (ctx : Context)
    (hc : ctx∈(start (indices p.maxBlocks t1 t2) ([],[]) st).support) :
    Good p T (2^t2) ctx := by
  cases st with
  | some c =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hc
    exact h
  | none =>
    obtain ⟨i,hi,rfl⟩ := (PMF.mem_support_map_iff ..).mp hc
    obtain ⟨w,hw,hi⟩ := (PMF.mem_support_bind_iff ..).mp hi
    obtain ⟨j,hj,rfl⟩ := (PMF.mem_support_map_iff ..).mp hi
    exact ⟨sample_bound _ _ _ hw,sample_bound _ _ _ hj,by simp [Cap.Good],
      by simp [NodesOK],by simp [validKeys]⟩

theorem read_length {s k n : ℕ} {V : Word → Word} (fnc : Word → Word → Word)
    (hf : ∀ a x : Word,a.length=k → x.length=n → (fnc a x).length=k)
    (hv : ∀ x : Word,x.length=n → (V x).length=k) (x : Word) (hx : x.length=n)
    (c : Cell) (hok : keyOK k c) (z : Word × Cell)
    (hz : z∈(LazyChildren.read (prfP s k n) fnc V x c).support) : z.1.length=k := by
  cases c with
  | inr o =>
    cases o with
    | none => obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact hv x hx
    | some a => obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact hf a x hok hx
  | inl tbl =>
    simp only [LazyChildren.read] at hz
    split at hz
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;simp [PRF.funWord,prfP]
    · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact BitString.length_of_mem_support_uniformList hy

theorem inner_length (s k n level pos : ℕ) (F : Word → Word → Word) (V : Word → Word)
    (hf : ∀ a x : Word,a.length=k → x.length=n → (F a x).length=k)
    (hv : ∀ x : Word,x.length=n → (V x).length=k) (xs : List Word)
    (hx : ∀ x∈xs,x.length=n) (ts : Nodes) (ht : validKeys k ts) (z : Word × Nodes)
    (hz : z∈(LazySim.inner (prfP s k n) F V level pos xs ts).support) : z.1.length=k := by
  unfold LazySim.inner at hz
  split at hz
  · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact BitString.length_of_mem_support_uniformList hy
  · rename_i hlong
    rw [dispatch_walk] at hz
    obtain ⟨c,hc,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨r,hr,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    have hidx : level<xs.length := by omega
    have hw : (xs.getD level []).length=n := by
      rw [List.getD_eq_getElem _ _ hidx];exact hx _ (List.getElem_mem hidx)
    exact length_cascade F k n hf _ _ (read_length F hf hv _ hw c (choose_ok _ _ _ _ _ _ _ ht _ hc) _ hr)
      (fun a ha => hx _ (List.mem_of_mem_drop ha))

theorem local_good (s k n ell s' T I : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (q a : Word) (ha : a.length=k) (ctx : Context) (hg : Good (cp (prfP s k n) ell s') T I ctx)
    (z : Word × Private) (hz : z∈(localStep s k n ell s' T f q a ctx).support) :
    Inv (cp (prfP s k n) ell s') T I z.2 ∧ z.1.length≤k := by
  classical
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  unfold capped at hy
  split at hy
  · rename_i hcap
    unfold pfW at hy
    split at hy
    · rename_i xs hd
      split at hy
      · rename_i hacc
        split at hy
        · rename_i e he
          obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
          exact ⟨hg,(hg.2.2.1.2 e (List.mem_of_find?_eq_some he)).2.le⟩
        · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
          rw [dispatch_eq s k n ell ctx.1.1 ctx.1.2 f F _ hc hw (fun _ _ => ha) xs ctx.2.2
            hg.2.2.2.2 hacc.2.1.1 hacc.2.1.2] at hr
          have hl := inner_length s k n _ _ F _ (length_of_computes _ _ _ hc hw rfl)
            (fun _ _ => ha) xs hacc.2.1.2 _ hg.2.2.2.2 _ hr
          refine ⟨⟨hg.1,hg.2.1,⟨by simpa using hcap,?_⟩,?_,?_⟩,hl.le⟩
          · intro e he
            rcases List.mem_append.mp he with he|he
            · exact hg.2.2.1.2 e he
            · obtain rfl := List.mem_singleton.mp he;exact ⟨hacc.2.1,hl⟩
          · simpa [cp,prfP,NMAC.cascadeParams] using inner_growth (prfP s k n) F _ ell _ _ _ xs hacc.2.1.1 hacc.2.1.2 _ hg.2.2.2.1 _ hr
          · exact preserve s k n _ _ F _ xs _ hg.2.2.2.2 _ hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact ⟨hg,Nat.zero_le _⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact ⟨hg,Nat.zero_le _⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;exact ⟨hg,Nat.zero_le _⟩

end Foundations.Cascade.ReachablePacket

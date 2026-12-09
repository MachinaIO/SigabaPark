import Definitions.Def_Foundations_RSATDF_GenMain

/-!
# The RSA key generator machine: well-formedness and the output law

* `wf_gProg`, `cf_rest`: the key generator is well formed; everything after the coins is
  coin-free.
* `law_gProg_out`: from any input, the output register has the law of `pair2` on two halves of
  `2 (ℓ − 1) T` fair coins, mapped to the output words.
* `pairSampler_eq`: `RSATDF.pairSampler` is that law (the two rejection loops are scans over the
  two halves, `MachineLemmas.map_firstGood`, `MachineLemmas.primeCand_eq`).
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Cslib

namespace Cfg

variable (c : Cfg)

theorem wf_initCT (T : ℕ) : (initCT T).WF := ⟨trivial, NumberKit.wf_emitW _ _⟩

theorem cf_initCT (T : ℕ) : (initCT T).CoinFree := by
  have := NumberKit.coinFree_emitW rCT (List.replicate T true)
  simp only [Prog.CoinFree] at *
  simp [initCT, Prog.coinFreeB, this]

theorem wf_scan {ℓ W : ℕ} (ew : List Bool) {FD RES CMP : Fin NM} (h3 : Regs3 FD RES CMP)
    (hP : c.P.WF) (hQ : c.Q.WF) : XProg.WF (c.scan ℓ W ew FD RES CMP) :=
  ⟨c.wf_body ℓ W ew FD RES CMP hP hQ, c.pres_body ℓ W ew h3⟩

theorem wf_fin (ℓ W : ℕ) (ew : List Bool) (fb : ℕ × ℕ) (hQ : c.Q.WF) :
    XProg.WF (c.fin ℓ W ew fb) :=
  ⟨⟨⟨⟨trivial, NumberKit.wf_emitW _ _, trivial, NumberKit.wf_emitW _ _⟩,
      ⟨trivial, NumberKit.wf_emitW _ _, trivial, NumberKit.wf_emitW _ _⟩, trivial⟩,
    trivial, NumberKit.wf_emitW _ _, trivial, trivial, NumberKit.wf_emitW _ _⟩,
   WF.map uN_inj ModArith.wf_mulModP,
   ⟨trivial, trivial, trivial, trivial, NumberKit.wf_emitW _ _, trivial, trivial, trivial, trivial⟩,
   WF.map uF_inj ModArith.wf_mulModP,
   ⟨trivial, NumberKit.wf_emitW _ _, trivial, NumberKit.wf_moveN _ _ _⟩,
   ⟨⟨trivial, trivial⟩, hQ, trivial, trivial, wf_clears _ _⟩,
   ⟨trivial, NumberKit.wf_frameMoveN _ _ _, NumberKit.wf_emitW _ _, NumberKit.wf_frameMoveN _ _ _,
     NumberKit.wf_frameMoveN _ _ _, NumberKit.wf_emitW _ _⟩⟩

theorem wf_gProg {ℓ W : ℕ} (T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) (hP : c.P.WF) (hQ : c.Q.WF) :
    XProg.WF (c.gProg ℓ W T ew fb) :=
  ⟨Foundations.DHM.wf_coinsP _ _ _, wf_initCT T, c.wf_scan ew regs3_p hP hQ, wf_initCT T,
    c.wf_scan ew regs3_q hP hQ, c.wf_fin ℓ W ew fb hQ⟩

theorem cf_fin (ℓ W : ℕ) (ew : List Bool) (fb : ℕ × ℕ) (hQ : c.Q.CoinFree) :
    XProg.CoinFree (c.fin ℓ W ew fb) := by
  have h1 := NumberKit.coinFree_emitW rPR (toBits ℓ fb.1)
  have h2 := NumberKit.coinFree_emitW rQR (toBits ℓ fb.2)
  have h3 := NumberKit.coinFree_emitW rMD (toBits W (2 ^ (2 * ℓ)))
  have h4 := NumberKit.coinFree_emitW rX (List.replicate (W - ℓ) false)
  have h5 := NumberKit.coinFree_emitW rA1 ew
  have h6 := NumberKit.coinFree_moveN rA2 rPHI W
  have h7 := NumberKit.coinFree_frameMoveN rOUT rNN (2 * ℓ)
  have h8 := NumberKit.coinFree_frameMoveN rOUT rN2 (2 * ℓ)
  have h9 := NumberKit.coinFree_frameMoveN rOUT rDO W
  have h10 := NumberKit.coinFree_emitW rOUT [false]
  have h11 := Prog.coinFree_mapP uN (Foundations.DHM.coinFree_of_noGrow ModArith.noGrow_mulModP)
  have h12 := Prog.coinFree_mapP uF (Foundations.DHM.coinFree_of_noGrow ModArith.noGrow_mulModP)
  have h13 := cf_clears (c.eM 0) (List.ofFn c.eQ)
  simp only [Prog.CoinFree] at *
  simp [fin, XProg.CoinFree, XProg.coinFreeB, Cfg.M, callQ, finA1, setFb, mul1, finA2, mul2, finA3,
    outP, nop, Prog.coinFreeB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hQ]

theorem cf_rest (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) (hP : c.P.CoinFree)
    (hQ : c.Q.CoinFree) : XProg.CoinFree (c.rest ℓ W T ew fb) :=
  XProg.coinFree_seq (cf_initCT T) (XProg.coinFree_seq (c.cf_body ℓ W ew _ _ _ hP hQ)
    (XProg.coinFree_seq (cf_initCT T) (XProg.coinFree_seq (c.cf_body ℓ W ew _ _ _ hP hQ)
      (c.cf_fin ℓ W ew fb hQ))))

/-! ### The law -/

theorem law_seqX (p q : XProg c.K) (s : Store c.K) :
    XProg.law (.seq p q) s = (XProg.law p s).bind (XProg.law q) := by
  simp [XProg.law, XProg.denote]; rfl

theorem law_M (p : Prog NM) (r : Regs) :
    XProg.law (c.M p) (c.St r) = (Prog.law p r).map c.St := by
  simp only [XProg.law, XProg.denote, Cfg.M, ProbComp.eval_map]
  rw [c.St_comp]
  congr 1
  funext g
  rw [XProg.embedF_eq_extend, c.extend_eM]

theorem map_congr_supp {α β : Type} (μ : PMF α) (f g : α → β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

/-- **The output law of the key generator program.** -/
theorem law_gProg_out {ℓ W T e : ℕ} (fb : ℕ × ℕ) (hs : c.Spec ℓ W) (hℓ : 3 ≤ ℓ)
    (h2W : 2 * ℓ + 1 ≤ W) (he : e < 2 ^ W) (hfb : fb ∈ RSA.primePairs ℓ e) (w : List Bool) :
    (XProg.law (c.gProg ℓ W T (toBits W e) fb) (c.St (inputStore rIN w))).map
        (fun s => s (c.eM rOUT)) =
      (BitString.uniformList ((ℓ - 1) * T + (ℓ - 1) * T)).map (fun u => c.outW ℓ W e
        (pair2 ℓ e T fb (u.take ((ℓ - 1) * T)) (u.drop ((ℓ - 1) * T)))) := by
  have hH : inputStore rIN w rH = [] := by
    rw [inputStore, Function.update_of_ne (by decide)]
  rw [gProg, law_seqX, law_M, Foundations.DHM.law_coinsP (by decide) _ _ hH, PMF.map_comp,
    PMF.bind_map]
  have hrest : ∀ s, XProg.law (c.rest ℓ W T (toBits W e) fb) s =
      PMF.pure (Prog.run (XProg.flat (c.rest ℓ W T (toBits W e) fb)) s) :=
    XProg.law_eq_run_flat_cf _ (c.cf_rest ℓ W T _ fb hs.cfP hs.cfQ)
  simp only [Function.comp_def, hrest]
  rw [show ∀ (μ : PMF (List Bool)) (f : List Bool → Store c.K),
    (μ.bind fun x => PMF.pure (f x)) = μ.map f from fun μ f => PMF.bind_pure_comp f μ,
    PMF.map_comp]
  rw [show 2 * ((ℓ - 1) * T) = (ℓ - 1) * T + (ℓ - 1) * T by ring]
  refine map_congr_supp _ _ _ fun u hu => ?_
  have hlen := BitString.length_of_mem_support_uniformList hu
  simp only [Function.comp_apply]
  have e1 : inputStore rIN w rR = [] := by rw [inputStore, Function.update_of_ne (by decide)]
  rw [e1, List.nil_append]
  exact c.run_rest_out fb hs hℓ h2W he hfb w u hlen

/-- **The pair sampler is the scan over two halves of fair coins.** -/
theorem pairSampler_eq (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) :
    RSATDF.pairSampler rp T fb =
      (BitString.uniformList ((rp.primeBits - 1) * T + (rp.primeBits - 1) * T)).map
        (fun u => pair2 rp.primeBits rp.e T fb (u.take ((rp.primeBits - 1) * T))
          (u.drop ((rp.primeBits - 1) * T))) := by
  set N := (rp.primeBits - 1) * T with hN
  have hL : ∀ S : Finset ℕ, RSATDF.tryLoop (RSATDF.primeCand rp.primeBits) S T =
      (BitString.uniformList N).map (MachineLemmas.firstGood (rp.primeBits - 1)
        (fun u0 => 2 ^ (rp.primeBits - 1) + val u0) S T) := by
    intro S
    rw [hN, MachineLemmas.map_firstGood, ← MachineLemmas.primeCand_eq]
  rw [← PMF.bind_pure_comp]
  simp only [Function.comp_def]
  rw [BitString.uniformList_bind_split N N
    (fun a b => PMF.pure (pair2 rp.primeBits rp.e T fb a b))]
  rw [RSATDF.pairSampler, RSATDF.pLoop, hL, PMF.bind_map]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rcases h : fgP rp.primeBits rp.e T a with _ | p
  · have : ∀ b, pair2 rp.primeBits rp.e T fb a b = fb := fun b => by simp [pair2, h]
    simp only [this, PMF.bind_const]
    unfold fgP at h; rw [h]; rfl
  · unfold fgP at h; rw [h]
    simp only [Option.elim, RSATDF.qLoop, hL, PMF.map_comp]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext b
    simp only [Function.comp_apply, pair2, fgP, h, fgQ, Option.elim]

end Cfg

end Foundations.RSATDF.Gen

import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_LamportAssembleU
import Definitions.Def_Foundations_LamportPostU
import Definitions.Def_Foundations_HashSign_Uniform

/-!
# Lamport inversion with a uniform reduction

A fetched one-way challenge feeds the public-key traversal, the inlined
signing adversary and the canonical extractor. The simulator retains one
copy of the one-way machine and one copy of the adversary.
-/
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

namespace Foundations.LamportUniformR
open SigabaNeo SigabaNeo.Inline Cslib Turing
open Foundations.Lamport Foundations.LamportR Foundations.GGMHM

noncomputable abbrev QK := QFetchU.kit
noncomputable abbrev HK (p : Params) := LamportTapeHandler.kit p

variable (p : Params) (k t : ℕ)

noncomputable def core (G : Machine) (A : Machine 1) :=
  (LamportAssembleU.pre p k t G).andThenLin ((inlM p QK (HK p) A).andThenLin (LamportPostU.machine p))

noncomputable def machine (G : Machine) (A : Machine 1) : Machine 1 :=
  QFetchU.machine [true] p.len (core p k t G A)

theorem inl_run (A : Machine 1) (f : List Bool → List Bool) (j : ℕ) (xs : List (List Bool))
    (y : List Bool) (hs : InvSt p (stOf p (xs.map f) xs j y)) :
    ((inlM p QK (HK p) A).andThenLin (LamportPostU.machine p)).run (encSt (stOf p (xs.map f) xs j y)) =
      (simRun p f j xs y A).map fun r => postN p j r.1 := by
  set a := advInput p ((xs.map f).set j y) with ha
  have hst : stOf p (xs.map f) xs j y = (a, j, xs, false) := rfl
  rw [Machine.run_andThenLin, inlM, Machine.run_inlineOracleInitP _ (HK p).H [] (jointO p) encSt
    (InvSt p) (stLen p) (HK p).q₀ (HK p).q₁ (ansBound p) (handlesP p (HK p) _)
    (fun s hs => length_encSt_le p s hs) _ hs _ rfl]
  have hJ : jointO p (Fin.last 1, []) (stOf p (xs.map f) xs j y) =
      PMF.pure (a, stOf p (xs.map f) xs j y) := by
    rw [hst]
    simp [jointO]
  rw [QK.law 1 [] (advLen p) A St (jointO p) [] _ (by
      rw [hJ]; intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact hs.adv), hJ, PMF.pure_bind, hst, runWith_jointO p A a j xs, PMF.map_comp,
    PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [LamportPostU.machine_run p r.1 (rel a j xs r.2) ⟨hs.adv, hs.pos, hs.keys, hs.words⟩]
  rfl

theorem core_run (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (hv : 0 < p.msgLen)
    (A : Machine 1) (y : List Bool) (hy : y.length = p.len) :
    (core p k t (g.machine IterOneWay.Alg.eval) A).run y =
      (NumberKit.expSampler (2 * p.msgLen) t).bind fun j =>
        (uniformWords p.len (2 * p.msgLen)).bind fun xs =>
          (simRun p f j xs y A).map fun r => postN p j r.1 := by
  rw [core, Machine.run_andThenLin, LamportAssembleU.run_pre p k t g f hf hfl hv y hy, PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler (by omega) hj
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hlen, hw⟩ := mem_support_uniformWords hxs
  simp only [Function.comp_apply]
  refine inl_run p A f j xs y ⟨?_, hj', hlen, hw⟩
  rw [stOf, length_advInput p _ (by simp [hlen]) (length_set_words p f xs j y hfl hw hy)]

theorem machine_law (g : Impl IterOneWay.sig) (f : List Bool → List Bool) (hv : 0<p.msgLen) (hf : Computes (owParams k p.len) g f)
    (hfl : ∀ x : List Bool, x.length = p.len → (f x).length = p.len) (A : Machine 1) :
    ReductionLawN p (owParams k p.len) g f (NumberKit.expSampler (2 * p.msgLen) t) A
      (machine p k t (g.machine IterOneWay.Alg.eval) A) := by
  unfold ReductionLawN ReductionLawP
  have hO : IterOneWay.iowOracle (owParams k p.len) g (Fin.last 0, [true]) none =
      (uniformWord p.len).map (fun x => (f x, some (f x))) := by
    have hI : IterOneWay.IsIndex (owParams k p.len) [true] := by
      simp [IterOneWay.IsIndex, unary, owParams]
    simp only [IterOneWay.iowOracle, if_pos hI]
    have e : (uniformWord (owParams k p.len).len).bind (fun x => IterOneWay.iter (owParams k p.len) g
        [true].length x) = (uniformWord p.len).bind (fun x => PMF.pure (f x)) := by
      apply Probability.PMF.bind_congr_on_support
      intro x hx
      have hxl := BitString.length_of_mem_support_uniformList hx
      rw [List.length_singleton, IterOneWay.iter_one]
      exact hf x hxl
    rw [e, show ((uniformWord p.len).bind fun x => PMF.pure (f x)) = (uniformWord p.len).map f from
      PMF.bind_pure_comp f _, PMF.map_comp]
    rfl
  have hB : ∀ r ∈ (IterOneWay.iowOracle (owParams k p.len) g (Fin.last 0, [true]) none).support,
      r.1.length ≤ p.len := by
    rw [hO]
    intro r hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact le_of_eq (hfl x (BitString.length_of_mem_support_uniformList hx))
  unfold machine
  rw [QFetchU.machine_law [true] p.len _ _ _ hB, hO, PMF.bind_map]
  have hC : ∀ x ∈ (uniformWord p.len).support,
      (Function.comp (fun r => (core p k t (g.machine IterOneWay.Alg.eval) A).runWith
        (fun q => IterOneWay.iowOracle (owParams k p.len) g (q.1.castSucc, q.2)) r.1 r.2)
        (fun x => (f x, some (f x)))) x =
      (NumberKit.expSampler (2 * p.msgLen) t).bind fun j =>
        (uniformWords p.len (2 * p.msgLen)).bind fun xs =>
          (simRun p f j xs (f x) A).map fun r => (postN p j r.1, some (f x)) := by
    intro x hx
    have hxl := BitString.length_of_mem_support_uniformList hx
    simp only [Function.comp_apply]
    rw [runWith_closed, core_run p k t g f hf hfl hv A (f x) (hfl x hxl), PMF.map_bind]
    congr 1
    funext j
    rw [PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl
  rw [Probability.PMF.bind_congr_on_support _ _ _ hC, PMF.bind_comm]
  congr 1
  funext j
  unfold redJP
  rw [PMF.bind_comm]


def mapC (pw : List Bool) (n q : ℕ) :=
  let N := LamportPrepU.mapBound pw n q
  KM*(N+4*(8*(N+1)+2)+((q+1)+(2*(5*(N+1)+2)+1))+2)^2+
    KL*(N+q+LamportMap.stepCost pw n N+LamportMap.finCost N+1)^8

def preC (p : Params) (k t : ℕ) :=
  let q := 2*p.msgLen
  let pw := owPw p k
  500000*(500000*LamportPrepU.sampleCost pw p.len q t*mapC pw p.len q)*LamportAssembleU.assemCost p

theorem pre_cost (G : Machine) (hv : 0<p.msgLen) :
    (LamportAssembleU.pre p k t G).cost ≤ preC p k t * G.cost^6 := by
  let pw := owPw p k
  let q := 2*p.msgLen
  have h := LamportPrepU.public_cost G pw p.len q t (by dsimp [q];omega)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(500000*LamportPrepU.sampleCost pw p.len q t*(mapC pw p.len q*G.cost^6))*
      LamportAssembleU.assemCost p := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (LamportAssembleU.machine_cost p)
       _ = _ := by unfold preC;ring

def inlC (p : Params) :=
  let X := p.secBits+p.msgLen+p.len+1
  let U := 1+2*(9+660000*X^2)
  10*(360*3^(2*2+2+39)*(U+4)*(4*(2*2+2+39)+14+U))*fixFactor 0 +
    ((244255000*X^4+22000*X^2*2)+2*ansBound p+4*2+17)+4*stLen p+21

theorem init_cost :
    initFactorP (HK p).H (HK p).q₀ (HK p).q₁ (ansBound p) 0 (stLen p) ≤ inlC p := by
  let X := p.secBits+p.msgLen+p.len+1
  let U := 1+2*(9+660000*X^2)
  let Z := 1+∑ o,(9+((HK p).H o).states)
  obtain ⟨h0,h1,hs⟩ := LamportTapeHandler.uniform_bounds p
  have hZ : Z≤U := by
    simp only [Z,Fin.sum_univ_two,U,two_mul]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left (hs 0) _) (Nat.add_le_add_left (hs 1) _)) _
  have hsize : Nat.size Z ≤ U := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hZ
  change 10*(360*3^(2*2+2+39)*(Z+4)*(4*(2*2+2+39)+14+Nat.size Z))*fixFactor 0 +
    (((HK p).q₀+(HK p).q₁*2)+2*ansBound p+4*2+17)+4*stLen p+21 ≤ _
  unfold inlC
  dsimp only
  gcongr

def overhead (p : Params) (k t : ℕ) :=
  QFetchU.factor 0 1 p.len * (500000 * preC p k t *
    (500000*(inlC p * QFetchU.factor 1 0 (advLen p))*LamportPostU.factor p))

theorem machine_cost (G : Machine) (A : Machine 1) (hv : 0<p.msgLen) :
    (machine p k t G A).cost ≤ overhead p k t*G.cost^6*A.cost := by
  have h := Machine.cost_inlineOracleInitP_le (QK.F 1 [] (advLen p) A) (HK p).H []
    (stLen p) (HK p).q₀ (HK p).q₁ (ansBound p)
  have hi : (inlM p QK (HK p) A).cost ≤ inlC p*(QFetchU.factor 1 0 (advLen p)*A.cost) :=
    h.trans (Nat.mul_le_mul (init_cost p) (QK.cost_le ..))
  have hpost := LamportPostU.machine_cost p
  have hpre := pre_cost p k t G hv
  have hpair := (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hi) hpost)
  have hcore := (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hpre) hpair)
  apply (QFetchU.machine_cost [true] p.len _).trans
  apply (Nat.mul_le_mul_left _ hcore).trans (le_of_eq ?_)
  simp only [List.length_singleton,overhead]
  ring

open HashSignU

theorem lengths (p : Params) (k : ℕ) :
    (owPw p k).length=2*k+2*p.len+5 ∧ (sigPw p).length=2*p.secBits+4*p.msgLen+4 := by
  constructor
  · simp [owPw,IterOneWay.paramsWord,owParams,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,
      Tape.Prog.length_frame,unary];ring
  · simp [sigPw,Signature.paramsWord,sigParams,PRFMAC.length_two,encFinset,unary,
      Tape.Prog.encodeTuple_single];ring

theorem overhead_uniform : ∃ K d : ℕ,∀ p k t,
    overhead p k t ≤ K*(p.secBits+p.len+p.msgLen+k+t+1)^d := by
  apply Exists.intro;apply Exists.intro;intro p k t
  let Z := p.secBits+p.len+p.msgLen+k+t+1
  have hZ : 1≤Z := by dsimp [Z];omega
  have h1 : p.secBits≤1*Z^1 := by simp [Z];omega
  have h2 : p.len≤1*Z^1 := by simp [Z];omega
  have h3 : p.msgLen≤1*Z^1 := by simp [Z];omega
  have h4 : k≤1*Z^1 := by simp [Z];omega
  have h5 : t≤1*Z^1 := by simp [Z];omega
  have h6 : 2*p.msgLen-1 ≤ 2*Z^1 := by simp [Z];omega
  change overhead p k t ≤ _ * Z ^ _
  unfold overhead QFetchU.factor preC inlC mapC LamportPrepU.sampleCost LamportPrepU.B
    LamportMap.stepCost LamportMap.finCost LamportPrepU.mapBound LamportAssembleU.assemCost
    LamportAssembleU.cap LamportPostU.factor LamportPostU.checkCost LamportPostU.B LamportPostU.N
    stLen ansBound canonLen
  simp only [LamportTapeHandler.advLen_eq,(lengths p k).1,(lengths p k).2]
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

end Foundations.LamportUniformR

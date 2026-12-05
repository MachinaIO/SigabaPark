import Definitions.Def_Foundations_GeneralLamportVerifyPack
import Definitions.Def_Foundations_GeneralLamportSign

/-! Native verification, with a bounded input guard and deterministic message
encoding. Oversized inputs are replaced by a fixed malformed request on a
valid reference message. The padding argument checks even an arbitrary
adversarial bit string against the ordered list of public targets. -/
namespace Foundations.GeneralLamport.Native.Verify
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open Yao.PrepWriter Cascade.PacketRoute
open VerifyPack (fill)

def width (w n : ℕ) := n*(2*w+1)
def limit (pw : W) (v w n : ℕ) := 2*(pw.length+v+2*width w n)+4
def span (pw : W) (v w n : ℕ) := 10*(limit pw v w n+n+v+1)
def bad (w n : ℕ) := List.replicate (width w n+1) false
def dummy (w n : ℕ) := List.replicate n (fill w)
def fallback (pw m0 : W) (w n : ℕ) := encodeTuple [pw,encodeTuple (dummy w n),m0,bad w n]
def guardP (d : W) : Prog 42 := .ifBlank 0 (putW 41 d) (.prim (.copy 41 0))
noncomputable def guardM (L : ℕ) (d : W) := pM (guardP d) L
theorem flags (d : W) : (guardP d).LoopFree ∧ (guardP d).CoinFree :=
  ⟨⟨loopFree_putW ..,trivial⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,rfl⟩⟩

theorem guard_run (L : ℕ) (d u : W) (hu : u.length≤L) :
    (guardM L d).run u=PMF.pure (if u=[] then d else u) := by
  rw [guardM,run_pM _ (flags _).1 (flags _).2 _ _ hu,guardP,run_ifBlank]
  by_cases h : u=[] <;> simp [inputStore,h,run_putW,run_prim,Prim.apply]

noncomputable def order (L : ℕ) := route L [4,2,1,3] (tuple [field L 1,field L 2,field L 3])

theorem order_run (L : ℕ) (pw pk m σ : W) (h : (encodeTuple [pw,pk,m,σ]).length≤L) :
    (order L).M.run (encodeTuple [pw,pk,m,σ])=PMF.pure (encodeTuple [m,pk,σ]) := by
  have ht (x : W) (hx : x∈[pw,pk,m,σ]) := List.take_of_length_le ((field_len _ x hx).trans h)
  rw [order,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  simp (config := {decide := true}) [value_tuple,field,slice,env,port,ld,updApp,ht]

noncomputable def main (pw f0 : W) (v w n level : ℕ) (E G : Machine) :=
  let L := span pw v w n
  (order L).M.andThenLin ((Carry.onFirst E L).andThenLin
    ((VerifyPack.machine L w n f0).M.andThenLin (LamportVerU.machine (VerifyPack.params w n) level G)))

noncomputable def verifier (pw m0 f0 : W) (v w n level : ℕ) (E G : Machine) :=
  let B := limit pw v w n
  (truncMP B).andThenLin ((guardM B (fallback pw m0 w n)).andThenLin (main pw f0 v w n level E G))

open Classical in
noncomputable def verdict (w : ℕ) (f : W → W) (ts : List W) (σ : W) : W :=
  if Native.Accepts w f ts σ then [true] else [false]

theorem main_run (q : Signature.Params) (v w n level : ℕ) (E : Machine) (P : W → Finset (Fin n))
    (he : Encoding q n P E) (g : Impl IterOneWay.sig) (f : W → W)
    (hf : Lamport.Computes (Lamport.owParams level w) g f) (hfl : ∀ x : W,x.length=w → (f x).length=w)
    (m σ : W) (ys : List W) (hm : Signature.IsMsg q m) (hl : ys.length=n)
    (hw : ∀ y∈ys,y.length=w)
    (h1 : (encodeTuple [Signature.paramsWord q,encodeTuple ys,m,σ]).length≤span (Signature.paramsWord q) v w n)
    (h2 : (encodeTuple [m,encodeTuple ys,σ]).length≤span (Signature.paramsWord q) v w n)
    (h3 : (encodeTuple [mask (P m),encodeTuple ys,σ]).length≤span (Signature.paramsWord q) v w n) :
    (main (Signature.paramsWord q) (f (fill w)) v w n level E (g.machine IterOneWay.Alg.eval)).run
      (encodeTuple [Signature.paramsWord q,encodeTuple ys,m,σ]) =
      PMF.pure (encodeTuple [verdict w f (select (mask (P m)) ys) σ]) := by
  classical
  let bs := mask (P m)
  have hb : bs.length=n := by simp [bs,mask]
  let ts := VerifyPack.targets (f (fill w)) bs ys
  let ds := VerifyPack.doubled ts
  let lp := VerifyPack.params w n
  have hts : ts.length=n := by
    simpa [ts,VerifyPack.targets,hb] using (VerifyPack.slots bs ys (hb.trans hl.symm)).trans hb
  have hds : ds.length=2*n := by
    change (VerifyPack.doubled ts).length=2*n
    rw [← hts];induction ts with
    | nil => rfl
    | cons x xs ih => simp [VerifyPack.doubled,Nat.mul_succ] at *;omega
  have hsel (bs' : W) (zs : List W) (hz : ∀ z∈zs,z.length=w) : ∀ z∈select bs' zs,z.length=w := by
    induction bs' generalizing zs with
    | nil => simp [select]
    | cons b bs' ih =>
      cases zs with
      | nil => simp [select]
      | cons z zs =>
        have hh := ih zs (fun x h => hz x (.tail _ h))
        cases b
        · exact hh
        · exact List.forall_mem_cons.mpr ⟨hz z (.head ..),hh⟩
  have ht : ∀ y∈ts,y.length=w := by
    intro y h
    rcases List.mem_append.mp h with hy|hy
    · rw [(List.mem_replicate.mp hy).2];exact hfl _ (by simp [fill])
    · exact hsel bs ys hw y hy
  have hd : ∀ y∈ds,y.length=w := by
    intro y h
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp h
    have : y=z := by simpa using hy
    exact this ▸ ht z hz
  have pack := VerifyPack.machine_run (span (Signature.paramsWord q) v w n) w (f (fill w)) bs ys σ
    (hb.trans hl.symm) hw h3
  rw [hb] at pack
  rw [main,Machine.run_andThenLin,order_run _ _ _ _ _ h1,PMF.pure_bind,Machine.run_andThenLin,
    encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using h2),
    he.run m hm,PMF.pure_map,PMF.pure_bind]
  change ((VerifyPack.machine _ w n _).M.andThenLin _).run (encodeTuple [bs,encodeTuple ys,σ])=_
  rw [Machine.run_andThenLin,pack,PMF.pure_bind,LamportVerU.machine_run lp level g f hf hfl ds
    (List.replicate n false) (VerifyPack.candidate (fill w) bs σ) hds hd (by simp [lp,VerifyPack.params])]
  have ha := VerifyPack.accepts w f ys bs σ (hb.trans hl.symm)
  rw [hb] at ha
  simp only [Lamport.verifyOut,verdict,lp,VerifyPack.params,ds,ts,ha,bs]

theorem verifier_run (q : Signature.Params) (v w n level : ℕ) (m0 : W) (E : Machine)
    (P : W → Finset (Fin n)) (he : Encoding q n P E) (g : Impl IterOneWay.sig) (f : W → W)
    (hf : Lamport.Computes (Lamport.owParams level w) g f) (hfl : ∀ x : W,x.length=w → (f x).length=w)
    (m σ : W) (ys : List W) (hm : Signature.IsMsg q m) (hv : m.length≤v)
    (hm0 : Signature.IsMsg q m0) (hv0 : m0.length≤v) (hl : ys.length=n) (hw : ∀ y∈ys,y.length=w) :
    (verifier (Signature.paramsWord q) m0 (f (fill w)) v w n level E (g.machine IterOneWay.Alg.eval)).run
      (encodeTuple [Signature.paramsWord q,encodeTuple ys,m,σ]) =
      PMF.pure (encodeTuple [verdict w f (select (mask (P m)) ys) σ]) := by
  classical
  let pw := Signature.paramsWord q
  let B := limit pw v w n
  have hwidth (zs : List W) (hlen : zs.length=n) (hz : ∀ y∈zs,y.length=w) :
      (encodeTuple zs).length=width w n := by rw [Glue.length_encodeTuple_eq _ w hz,hlen,width]
  have small (a : W) (zs : List W) (hlen : zs.length=n) :
      (select (mask (P a)) zs).length ≤ n := by
    have h := VerifyPack.slots (mask (P a)) zs (by simp [mask,hlen])
    simp only [mask,List.length_ofFn] at h ⊢;omega
  have runMain (a t : W) (zs : List W) (ha : Signature.IsMsg q a) (hal : a.length≤v)
      (hsl : t.length≤B+1) (hz : zs.length=n) (hzw : ∀ y∈zs,y.length=w) :=
    main_run q v w n level E P he g f hf hfl a t zs ha hz hzw
      (by rw [PRFMAC.length_four,hwidth zs hz hzw];change _≤10*(B+n+v+1)
          dsimp only [B,limit,pw] at *;omega)
      (by rw [PRFMAC.length_three,hwidth zs hz hzw];change _≤10*(B+n+v+1)
          dsimp only [B,limit,pw] at *;omega)
      (by rw [PRFMAC.length_three,hwidth zs hz hzw];simp only [mask,List.length_ofFn]
          change _≤10*(B+n+v+1);dsimp only [B,limit,pw] at *;omega)
  let raw := encodeTuple [pw,encodeTuple ys,m,σ]
  rw [verifier,Machine.run_andThenLin,run_truncMP,PMF.pure_bind]
  change ((guardM B (fallback pw m0 w n)).andThenLin _).run (Glue.cut B id [] raw)=_
  rw [Machine.run_andThenLin,Glue.cut]
  by_cases h : raw.length≤B
  · have hn : raw≠[] := by simp [raw,encodeTuple_cons,MultiTapeTM.frame]
    rw [if_pos h,id_eq,guard_run _ _ _ h,if_neg hn,PMF.pure_bind]
    exact runMain m σ ys hm hv (by exact Nat.le_succ_of_le ((field_len _ σ (by simp : σ∈[pw,encodeTuple ys,m,σ])).trans h)) hl hw
  · rw [if_neg h,guard_run _ _ _ (by simp),if_pos rfl,PMF.pure_bind]
    have hd : (dummy w n).length=n := by simp [dummy]
    have hdw : ∀ y∈dummy w n,y.length=w := by simp [dummy,fill]
    have hs : (bad w n).length≤B+1 := by simp [bad,B,limit];omega
    rw [show fallback pw m0 w n=encodeTuple [pw,encodeTuple (dummy w n),m0,bad w n] from rfl,
      runMain m0 _ _ hm0 hv0 hs hd hdw]
    have deny (a t : W) (zs : List W) (hz : zs.length=n) (ht : width w n<t.length) :
        verdict w f (select (mask (P a)) zs) t=[false] := by
      have hn : ¬ Native.Accepts w f (select (mask (P a)) zs) t := by
        intro ha
        exact (Nat.not_le_of_lt ht) ((exact_length ha).le.trans (Nat.mul_le_mul_right _ (small a zs hz)))
      simp [verdict,hn]
    have hsig : width w n<σ.length := by
      dsimp only [raw,B] at h
      rw [PRFMAC.length_four,hwidth ys hl hw,limit] at h;omega
    rw [deny _ _ _ hd (by simp [bad]),deny _ _ _ hl hsig]

theorem route_det (L : ℕ) (ins : List (Fin 42)) (w : Writer) : (route L ins w).M.Deterministic :=
  LamportEntryU.det_parse _ _ _ _ (w.cf 0)

theorem deterministic (pw m0 f0 : W) (v w n level : ℕ) (E G : Machine)
    (he : E.Deterministic) (hg : G.Deterministic) : (verifier pw m0 f0 v w n level E G).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact deterministic_boundedM _ (cf_truncP _) _
  apply Carry.deterministic_andThenLin
  · exact Kit.deterministic_machineC (.prog (guardP (fallback pw m0 w n))) (flags (fallback pw m0 w n)).2 _ _ _
  apply Carry.deterministic_andThenLin
  · exact route_det _ _ _
  apply Carry.deterministic_andThenLin
  · exact Carry.deterministic_onFirst _ he _
  apply Carry.deterministic_andThenLin
  · exact route_det _ _ _
  · exact LamportVerU.det _ _ _ hg

end Foundations.GeneralLamport.Native.Verify

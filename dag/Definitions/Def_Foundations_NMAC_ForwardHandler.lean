import Definitions.Def_Foundations_NMAC_ForwardTail

/-! # The keyed forwarding routine for the outer PRF hop -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.MRoutine Foundations.EtMR Foundations.GGMRoutine Foundations.Yao.HandlerLocal

noncomputable def handler (M : Machine) (T k n : ℕ) :=
  let E := 2*k+1
  fwdF ((liftOps (ops' := 1) (phases T E M)).seq (tailPhase M)) (tT T E M + tailTime n T E)

private theorem eval_request (s k n m s' : ℕ) (pad : List Bool) (F V) (f : Impl PRF.sig)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (hp : k + pad.length = n) (hn : 1 ≤ n) (a q : List Bool) (ha : a.length = k) :
    let p := pN s k n m s'
    let x := hostWord p pad F a q
    x.length ≤ n ∧ PRF.evalOracle n (fun x => PMF.pure (V x)) (0,x) () =
      PMF.pure (answer p pad F V a q,()) := by
  classical
  dsimp only
  unfold hostWord answer HMAC.RedInput.answer
  cases h : decodeBy PrefixFreePRF.tupleEmb q with
  | none => simp [PRF.evalOracle,show 0 ≠ n by omega]
  | some xs =>
    by_cases hi : PrefixFreePRF.IsInput (pN s k n m s') xs
    · have hh := length_cascade F k n (length_of_computes _ _ _ hc hw rfl) xs a ha hi.2
      simp [hi,hashH,PRF.evalOracle,hh,hp]
    · simp [hi,PRF.evalOracle,show 0 ≠ n by omega]

private theorem enc_len (k : ℕ) (st : Option (List Bool)) (hg : good k st) :
    (encodeKey st).length ≤ 2*k+1 := by
  cases st with
  | none => simp [encodeKey]
  | some a => change a.length = k at hg; simp [encodeKey,length_frame,hg]

private theorem key_len {k : ℕ} {st : Option (List Bool)} (hg : good k st)
    {a : List Bool} (ha : a ∈ (keys k st).support) : a.length = k := by
  cases st with
  | none => exact BitString.length_of_mem_support_uniformList ha
  | some t => rw [keys,PMF.mem_support_pure_iff] at ha; subst a; exact hg

theorem handler_joint (s k n m s' : ℕ) (pad : List Bool) (f : Impl PRF.sig) (F V)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (hp : k + pad.length = n) (hn : 1 ≤ n) (T : ℕ) (q : List Bool)
    (st : Option (List Bool)) (hq : q.length ≤ T) (hg : good k st) (o : Fin 1) :
    let M := transform s k n m pad f T
    Relay.FwdRuns (PRF.evalOracle n (fun x => PMF.pure (V x))) (handler M T k n)
      (Inline.layout q [] (encodeKey st))
      (fun u => (joint k T (answer (pN s k n m s') pad F V) (o,q) (st,u)).map
        (fun r => (Inline.layout q r.1 (encodeKey r.2.1),r.2.2))) := by
  intro M
  let E := 2*k+1
  let p := pN s k n m s'
  let O := PRF.evalOracle n (fun x => PMF.pure (V x))
  let x := fun a => hostWord p pad F a q
  let es := encodeKey st
  let draw := program M T E q es
  let store := fun a => G M q (lv (ComparePhase.request (x a) T) (encodeKey (some a)))
  have hM := run_transform s k n m s' pad f F hc hw T q st hq hg
  have ht : q.take (T+1) = q := List.take_of_length_le (by omega)
  have hd : ProbComp.eval draw = (keys k st).map store := by
    simp only [draw,program,ProbComp.eval_map,ht]
    change (M.run (encodeTuple [q,es])).map _ = _
    rw [hM,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro a ha
    have hh : encodeTuple [ComparePhase.request (x a) T,encodeKey (some a)] ∈
        (M.run (encodeTuple [q,es])).support := by
      rw [hM]; exact (PMF.mem_support_map_iff ..).mpr ⟨a,ha,rfl⟩
    have hl := MLoop.length_le_time_of_mem_run _ _ _ hh
    rw [GGMRoutine.len_pair] at hl
    change G M q ((GGMRoutine.stC (NN T E M)).run (Function.update (GGMRoutine.vA q es) 41 (encodeTuple [ComparePhase.request (x a) T,encodeKey (some a)]))) = store a
    rw [GGMRoutine.run_stC _ _ _ _ _ (by unfold NN; omega) (by unfold NN; omega)]
  have h1 := opened M T E q es (enc_len k st hg)
  have h12 := h1.seq (runs_tail M n T E) (by
    intro v hv w hh
    have hs := supp_sample hh
    change w ∈ (ProbComp.eval draw).support at hs
    rw [hd] at hs
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    have hl := key_len hg ha
    exact ⟨q,x a,encodeKey (some a),(eval_request s k n m s' pad F V f hc hw hp hn a q hl).1,
      enc_len k (some a) hl,rfl⟩)
  have hh := fwdRuns_of_sruns O _ _ h12 _ rfl
  convert hh using 1 <;> try rfl
  symm
  change (fun u => ProbOracleComp.runWith O ((ProbOracleComp.sample draw) >>= tailLaw M T) u) = _
  funext u
  cases u
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,hd,PMF.bind_map,PMF.bind_map]
  simp only [joint,lazyO,PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  have he := (eval_request s k n m s' pad F V f hc hw hp hn a q (key_len hg ha)).2
  simp only [Function.comp_apply,store,tailLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    G_eW,G_zero,lv,ite_true,read_request]
  change PMF.map _ (O (0,x a) ()) = _
  change O (0,x a) () = PMF.pure (answer p pad F V a q,()) at he
  rw [he,PMF.pure_map]
  simp [layout_G,Prod.map,Function.comp_def,p,x]

theorem red1_law (s k n m s' : ℕ) (pad : List Bool) (f : Impl PRF.sig) (F)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (hp : k+pad.length = n) (hn : 1 ≤ n) (A : Machine 1) :
    Red1Law s k n m s' pad F A (machine (handler (transform s k n m pad f A.time) A.time k n)
      A (PrefixFreePRF.paramsWord (pN s k n m s'))) :=
  red1 _ _ _ _ _ _ _ _ _ (fun V o q st hq hg =>
    handler_joint s k n m s' pad f F V hc hw hp hn A.time q st hq hg o)

end Foundations.NMAC.Forward

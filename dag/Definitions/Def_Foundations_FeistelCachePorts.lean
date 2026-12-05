import Definitions.Def_Foundations_FeistelCacheKernels

namespace Foundations.FeistelCachePorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing CSM NonceSealTape NonceRouteWorkspace
open FeistelCacheKernels

noncomputable def worker (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) :=
  if i<j then cached T n (N T n F) i else localM (N T n F) (F i)
noncomputable def front (T n : ℕ) (F : Fin 3 → Machine) := FeistelCacheWire.pass (N T n F)
noncomputable def back (T n : ℕ) (F : Fin 3 → Machine) := GGMHM.idM (width (N T n F))
noncomputable def pad (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) :=
  HashSignS.padM ((front T n F).tapes+(back T n F).tapes+∑ i,(worker T n F j i).tapes)
private theorem front_le (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) : (front T n F).tapes≤(pad T n F j).tapes := by
  change _ ≤ _+_+_;omega
private theorem back_le (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) : (back T n F).tapes≤(pad T n F j).tapes := by
  change _ ≤ _+_+_;omega
private theorem worker_le (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) : (worker T n F j i).tapes≤(pad T n F j).tapes := by
  have := FeistelSinglePort.slot (fun i => (worker T n F j i).tapes) i
  change _ ≤ _+_+_;omega
noncomputable def space (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) :=
  4*nn (carrier (N T n F))+4+(front T n F).cost+(back T n F).cost+∑ i,(worker T n F j i).cost
noncomputable def port (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) :=
  let C := carrier (N T n F)
  let M := pad T n F j
  let B := space T n F j
  if i=j then ExchangeRoutine.routine C (ops:=1) 0 M (front T n F) (back T n F) (front_le ..) (back_le ..) T n B false
  else LocalRoutine.routine C 1 M (worker T n F j i) (worker_le ..) T B false

noncomputable def localStep (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) (q : W) (s : ROM.State) :=
  if i<j then transition T n i q s else ((F i).run q).map fun w => (w,s)

theorem local_bounds (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) (q : W) (s : ROM.State) (ok : good T n s)
    (z : W × ROM.State) (hz : z∈(localStep T n F j i q s).support) :
    good T n z.2 ∧ z.1.length≤n+∑ i,(F i).time := by
  unfold localStep at hz
  split at hz
  · have h := ROMKDF.BoundedHost.step (h n) (T+1) (n+2) (addr n i q) s (addr_len ..).le ok z hz
    exact ⟨h.1,h.2.trans (Nat.le_add_right ..)⟩
  · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨ok,(ElGamalM.length_le_time_of_mem (F i) q w hw).trans ((FeistelSinglePort.slot (fun i => (F i).time) i).trans (Nat.le_add_left ..))⟩

theorem local_run (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) (q : W) (s : ROM.State) (ok : good T n s) (hq : q.length≤T) :
    (worker T n F j i).run (encodeTuple [enc T s,q])=
      (localStep T n F j i q s).map (fun z => encodeTuple [z.1,enc T z.2]) := by
  have sz := ROMKDF.CacheEncoding.size _ _ _ _ ok
  have hs : (enc T s).length≤N T n F := by unfold N;change (enc T s).length≤_ at sz;omega
  by_cases e : i<j
  · simpa only [worker,localStep,e,ite_true] using cached_law T n _ i q s ok (by unfold N;omega) (by unfold N;omega) hs
  · simpa only [worker,localStep,e,ite_false,PMF.map_comp,Function.comp_def] using
      local_law (N T n F) (F i) q (enc T s) (by unfold N;omega) hs

noncomputable def joint {σ : Type} (T n : ℕ) (F : Fin 3 → Machine) (j : Fin 3) (O : Fin 1 × W → StateT σ PMF W)
    (a : Fin 3 × W) (s : ROM.State × σ) :=
  if a.1=j then (O (0,a.2) s.2).map fun z => (z.1,s.1,z.2)
  else (localStep T n F j a.1 a.2 s.1).map fun z => (z.1,z.2,s.2)

theorem route {σ : Type} (T n : ℕ) (F : Fin 3 → Machine) (j i : Fin 3) (O : Fin 1 × W → StateT σ PMF W)
    (q : W) (s : ROM.State) (hq : q.length≤T) (ok : good T n s) (hr : ∀ t z,z∈(O (0,q) t).support → z.1.length≤n) :
    Relay.FwdRuns O (port T n F j i) (Inline.layout q [] (enc T s))
      (fun t => (joint T n F j O (i,q) (s,t)).map (fun z => (Inline.layout q z.1 (enc T z.2.1),z.2.2))) := by
  let WN := N T n F
  let C := carrier WN
  let M := pad T n F j
  let B := space T n F j
  let st := enc T s
  have sz := ROMKDF.CacheEncoding.size _ _ _ _ ok
  have hs : st.length≤WN := by change (enc T s).length≤_ at sz;dsimp [WN,N,st];omega
  have wT : T+1≤WN := by dsimp [WN,N];omega
  have wn : n≤WN := by dsimp [WN,N];omega
  have hC : 4096*WN≤nn C := by rw [show nn C=_ from width_eq WN];omega
  have hB : 4*nn C+4+(front T n F).cost+(back T n F).cost≤B := Nat.le_add_right .. 
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  have hin : (LocalRoutine.input false st (q.take (T+1))).length≤B := by
    simp [LocalRoutine.input,cut,GGM.length_encodeTuple'];omega
  by_cases e : i=j
  · subst i
    have lim : CommitQuery.limit C n=n := Nat.min_eq_left (by omega)
    have hx := NonceRouteExchange.step C O 0 M (front T n F) (back T n F) (front_le ..) (back_le ..) T n B q st q (encodeTuple [st])
      (by omega) (by omega) (by omega) (by have := (front T n F).time_le_cost;omega)
      (by have := (back T n F).time_le_cost;omega) hin
      (by simpa [LocalRoutine.input,cut,front,WN] using FeistelCacheWire.preserve WN q st (by omega) hs)
      (by omega) (by simp [GGM.length_encodeTuple'];omega) (fun a => PMF.pure (a.take n,st)) (by
        intro a
        rw [lim,PMF.pure_map]
        exact GGMHM.run_idM (width WN) _ (by have := List.length_take_le n a;simp [width,GGM.length_encodeTuple',length_frame];omega)) (by
        intro a z hz
        rw [PMF.mem_support_pure_iff] at hz;subst z
        have := List.length_take_le n a;change (a.take n).length<_ ∧ st.length<_;omega)
    simp only [port,ite_true,joint,PMF.map_comp,Function.comp_def]
    convert hx using 1 <;> try rfl
    funext t;rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    simp [List.take_of_length_le (hr t z hz),Function.comp_def,st]
  · have hy := FeistelSinglePort.slot (fun i => (worker T n F j i).cost) i
    have hx := LocalRoutine.runs_step C O M (worker T n F j i) (worker_le ..) T B q st (by omega) (by omega) (by omega)
      (by have := (worker T n F j i).time_le_cost;dsimp [B,space];omega) hin
      ((localStep T n F j i q s).map fun z => (z.1,enc T z.2)) (by
        simpa [PMF.map_comp,Function.comp_def,LocalRoutine.input,cut,st] using local_run T n F j i q s ok hq) (by
        intro z hz
        obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨inv,len⟩ := local_bounds T n F j i q s ok v hv
        have sz' := ROMKDF.CacheEncoding.size _ _ _ _ inv
        change (enc T v.2).length≤_ at sz'
        change v.1.length<_ ∧ (enc T v.2).length<_
        dsimp [WN,N] at hC;omega)
    simpa only [port,e,ite_false,joint,PMF.map_comp,Function.comp_def] using hx

end Foundations.FeistelCachePorts

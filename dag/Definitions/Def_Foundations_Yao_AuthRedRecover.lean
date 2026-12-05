import Definitions.Def_Foundations_Yao_AuthRedOrdinary

/-! Recover the terminal wire records from the retained honest coins. The
unused ideal slots are filled with zeros and the query and reference travel
through clear-circuit evaluation and record generation as auxiliary data. -/
namespace Foundations.Yao.AuthRedRecover
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib GlueP GGMHM ElGamalM PrepWriter

abbrev W := List Bool
def seed (p : Params) (κ : ℕ) (ρ : Rand p κ) :=
  PRF.funWord ((coinEquiv p κ).symm ρ) ++ List.replicate (OneShotSeed.slots p κ) false

theorem length_seed (p : Params) (κ : ℕ) (ρ : Rand p κ) :
    (seed p κ ρ).length = OneShotSeed.count p κ := by simp [seed,OneShotSeed.count,PRF.funWord_length]

theorem honest (p : Params) (ι κ : ℕ) (ρ : Rand p κ) :
    (OneShotSeed.decode p ι κ (seed p κ ρ)).1 = ρ := by
  have h := List.take_left (l₁ := PRF.funWord ((coinEquiv p κ).symm ρ)) (l₂ := List.replicate (OneShotSeed.slots p κ) false)
  rw [PRF.funWord_length] at h
  rw [HybridSeedRead.honest,seed,h]
  simp [readCoins,PRF.wordFun_funWord]

def field (r : Fin 40) (N : ℕ) := slice r 0 N
def packet (p : Params) (κ N : ℕ) := tuple [
  cat (field 5 N) (lit (Turing.MultiTapeTM.frame (AuthRedQuery.dummy p))),
  cat (lit [false]) (tuple [field 1 N,field 4 N]),
  cat (field 6 N) (lit (List.replicate (OneShotSeed.slots p κ) false))]
def program (p : Params) (κ N : ℕ) := rdL (2 : Fin 42) 7 (N+1) [3,4] ⨾
  rdL 3 7 (N+1) [5,6] ⨾ (packet p κ N).code 0
noncomputable def start (p : Params) (κ N : ℕ) := parseM [1,2] (program p κ N) (N+1) (4*N+2)
theorem cert (p : Params) (κ N : ℕ) : (program p κ N).LoopFree ∧ (program p κ N).CoinFree :=
  ⟨⟨lf_rdL ..,lf_rdL ..,(packet p κ N).lf 0⟩,
   SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) ((packet p κ N).cf 0))⟩

theorem run_start (p : Params) (κ N : ℕ) (Y ref x : W) (f : Circuit) (ρ : Rand p κ)
    (hy : Y.length ≤ N)
    (hb : (AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref).length ≤ N) :
    let q := encodeTuple [encCircuit f,x]
    (start p κ N).run (encodeTuple [Y,AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref]) =
      PMF.pure (KernelGuard.orig (AuthRedQuery.extend p q) false (encodeTuple [Y,ref]) (seed p κ ρ)) := by
  intro q
  let coins := PRF.funWord ((coinEquiv p κ).symm ρ)
  let raw := encodeTuple [q,coins]
  let arg := encodeTuple [raw,ref]
  have harg : AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref = arg := by
    simp [arg,raw,q,coins,AuthRedChannel.encode,AuthRedState.encode,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  rw [harg] at hb ⊢
  have hl := hb
  simp only [arg,raw,PRFMAC.length_two] at hl
  let s := ld ([1,2] : List (Fin 42)) [Y,arg]
  let u := Function.update (updApp s [3,4] [raw,ref]) (2 : Fin 42) []
  let v := Function.update (updApp u [5,6] [q,coins]) (3 : Fin 42) []
  have hu : run (rdL 2 7 (N+1) [3,4]) s = u := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw; simp at hw;rcases hw with rfl|rfl <;> (try simp only [raw,PRFMAC.length_two]) <;> omega
    · simp [s,ld,updApp,arg]
    · simp [s,ld,updApp]
  have hv : run (rdL 3 7 (N+1) [5,6]) u = v := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega
    · simp [u,s,ld,updApp,raw]
    · simp [u,s,ld,updApp]
  rw [start,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega)]
  change PMF.pure (run (program p κ N) s 41) = _
  rw [program,run_seq,hu,run_seq,hv,(packet p κ N).run_code _ _ (by simp [v,u,s,ld,updApp])]
  simp [packet,value_tuple,cat,field,lit,slice,env,port,put,v,u,s,ld,updApp,QueryBytes.enc_zero,
    KernelGuard.orig,AuthRedQuery.extend,seed,coins,List.take_of_length_le hy,
    List.take_of_length_le (by omega : q.length ≤ N),List.take_of_length_le (by omega : ref.length ≤ N),
    List.take_of_length_le (by omega : coins.length ≤ N)]

noncomputable def machine (p : Params) (κ j N : ℕ) :=
  let a := start p κ N
  let b := PrepLoad.machine p false a.time
  a.andThenLin (b.andThenLin (PrepBank.machine p κ j b.time))

theorem run_machine (p : Params) (ι κ j N : ℕ) (Y ref x : W) (f : Circuit) (ρ : Rand p κ)
    (hf : IsCircuit p f) (hx : IsInput p x) (hy : Y.length ≤ N)
    (hb : (AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref).length ≤ N) :
    (machine p κ j N).run (encodeTuple [Y,AuthRedChannel.encode p κ (some (f,x,ρ)) ++ Turing.MultiTapeTM.frame ref]) =
      PMF.pure (encodeTuple [encCircuit f,encodeTuple [Y,ref],
        encodeTuple (PrepBank.records p ι κ j (seed p κ ρ) (val f x))]) := by
  let a := start p κ N
  let b := PrepLoad.machine p false a.time
  let q := AuthRedQuery.extend p (encodeTuple [encCircuit f,x])
  have hs := run_start p κ N Y ref x f ρ hy hb
  have hp : OneShotParse.parse p false q = some (f,x) :=
    (AuthRedQuery.parse ..).trans ((AuthRedQuery.canonical ..).mpr ⟨hf,hx,rfl⟩)
  have hb₁ := MLoop.length_le_time_of_mem_run a _ (KernelGuard.orig q false (encodeTuple [Y,ref]) (seed p κ ρ)) (by rw [show a = start p κ N from rfl,hs];simp [q])
  have he := PrepLoad.run_machine hp (encodeTuple [Y,ref]) (seed p κ ρ) a.time hb₁
  have hb₂ := MLoop.length_le_time_of_mem_run b _ (encodeTuple [ClearWires.bank (f.wires x),encCircuit f,encodeTuple [Y,ref],seed p κ ρ]) (by rw [show b = PrepLoad.machine p false a.time from rfl,he];simp)
  rw [machine,Machine.run_andThenLin,hs,PMF.pure_bind,Machine.run_andThenLin,he,PMF.pure_bind]
  exact PrepBank.run_machine p ι κ j b.time f x _ _ hf hx (length_seed ..) hb₂

theorem inactive (p : Params) (ι κ j : ℕ) (ρ : Rand p κ) (f : Circuit) (x : W) (w : Fin (nW p)) :
    (PrepRowLaw.data ι κ j (seed p κ ρ) (val f x) w).key (!val f x w) = kOf ρ w (!val f x w) := by
  rw [PrepRowLaw.data_key,honest]

end Foundations.Yao.AuthRedRecover

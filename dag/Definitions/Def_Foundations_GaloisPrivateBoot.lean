import Definitions.Def_Foundations_GaloisRoundExchange
import Definitions.Def_Foundations_GaloisReservedFetch

/-! Initialize the private GCM key from the reserved block and give the source only its public input. -/
set_option maxRecDepth 8000
namespace Foundations.GaloisPrivateBoot
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace GGMHM GlueP ElGamalM
open GaloisRuntimeStream (W)
open GaloisReservedFetch (zero)
def req := encodeTuple [zero,[]]
noncomputable def before := boundedM (putW 41 req) 0
theorem beforeLaw (w : W) : before.run w=PMF.pure req := by
  rw [before,run_boundedM _ (loopFree_putW ..) (coinFree_putW ..),run_putW]
  simp
def write (x : W) : Prog 42 := putW 2 x ⨾ frmL 41 (x.length+128) [2,1]
noncomputable def afterM (x : W) := parseM [1] (write x) 129 257
theorem written (x k : W) (hk : k.length≤128) : (afterM x).run (encodeTuple [k])=PMF.pure (encodeTuple [x,k]) := by
  have lf : (write x).LoopFree := ⟨loopFree_putW ..,lf_frmL ..⟩
  have cf : (write x).CoinFree := Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,cf_frmL ..⟩
  rw [afterM,run_parseM _ (by unfold Reserved;decide) _ lf cf _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega),
    write,run_seq,run_putW,run_frmL_full 41 _ [2,1] _ (by decide) (by decide) (by simp [ld,updApp];omega)]
  simp [ld,updApp,clrL]
noncomputable def carrierB (T : ℕ) (x : W) := carrier (T+x.length+256)
noncomputable def port (T : ℕ) (x : W) (M : Machine) (hp : before.tapes≤M.tapes) (hn : (afterM x).tapes≤M.tapes) :=
  let C := carrierB T x
  ExchangeRoutine.routine C (ops:=1) 0 M before (afterM x) hp hn T 128 (4*nn C+4+before.cost+(afterM x).cost) false
theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (T : ℕ) (x : W) (M : Machine) (hp hn)
    (q k : W) (hq : q.length≤T) (hk : k.length≤128) :
    Relay.FwdRuns O (port T x M hp hn) (Inline.layout q [] k)
      (fun u => (O (0,zero) u).map fun z => (Inline.layout q x (z.1.take 128),z.2)) := by
  let C := carrierB T x
  have wid := width_eq (T+x.length+256)
  change nn C=nn (carrier 0)+4096*(T+x.length+256) at wid
  let K := 4*nn C+4+before.cost+(afterM x).cost
  have cap : CommitQuery.limit C 128=128 := Nat.min_eq_left (by omega)
  have h := NonceRouteExchange.step C O 0 M before (afterM x) hp hn T 128 K q k zero [] (by omega) (by omega)
    (by dsimp [K];omega) (by have := before.time_le_cost;dsimp [K];omega) (by have := (afterM x).time_le_cost;dsimp [K];omega)
    (by simp [LocalRoutine.input,List.take_of_length_le (show q.length≤T+1 by omega),K,GGM.length_encodeTuple'];omega)
    (beforeLaw _) (by simp [zero];omega) (by simp;omega) (fun a => PMF.pure (x,a.take 128)) (by
      intro a;simpa [cap,encodeTuple_cons,encodeTuple_nil] using written x (a.take 128) (List.length_take_le ..))
    (by intro a r hr;rw [PMF.mem_support_pure_iff] at hr;subst r;have := List.length_take_le 128 a;dsimp;omega)
  change Relay.FwdRuns O (ExchangeRoutine.routine C 0 M before (afterM x) hp hn T 128 K false) _ _
  convert h using 1
  funext u
  rw [←PMF.bind_pure_comp]
  simp only [Function.comp_def,PMF.pure_map]
end Foundations.GaloisPrivateBoot

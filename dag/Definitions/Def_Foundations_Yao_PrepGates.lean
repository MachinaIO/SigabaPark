import Definitions.Def_Foundations_Yao_PrepRoute
import Definitions.Def_Foundations_Yao_PrepJobs
import Definitions.Def_Foundations_EtM_RedCost

/-! The successful-query gate loop traverses the runtime gate encoding and
the prefetched host frames together, retaining the full fixed-stride wire bank. -/
namespace Foundations.Yao.PrepGates
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM GGMHM PrepWriter PrepJobs

def keep : List (Fin 42) := [1,29,35,36,41]
def st (gs : GateList) (bank cache c acc : Word) : Store 42 := ld keep [encGates gs,bank,cache,c,acc]

def host (h : Word → Word) (ι κ t m : ℕ) := (List.range' t m).flatMap (fun z => cache h ι κ z order)
theorem host_zero (h : Word → Word) (ι κ m : ℕ) : encodeTuple (host h ι κ 0 m) =
    HostBatch.reply h (κ+1) (HostBatch.points ι m) := by
  unfold host HostBatch.reply HostBatch.points
  rw [List.range_eq_range',List.map_flatMap]
  rfl

def one (p : Params) (pw : Word) (κ ι t : ℕ) := PrepRoute.core (PrepBank.bits p κ) (nW p) p.inputs t ⨾
  writes pw κ ι p.gates t order ⨾ EtMR.keepP keep
def loop (p : Params) (pw : Word) (κ ι : ℕ) : ℕ → ℕ → Prog 42
  | _,0 => nop 41
  | t,m+1 => one p pw κ ι t ⨾ loop p pw κ ι (t+1) m

theorem run_one {p : Params} (ι κ k j : ℕ) (F : Word → Word → Word) (f : Circuit) (x bank seed : Word)
    (hs : seed.length = OneShotSeed.count p κ) (h : Word → Word)
    (hb : bank = HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)) (t : Fin p.gates)
    (g : ℕ × ℕ) (gs : GateList) (tail c acc : Word) (hg : g.1 ≤ nW p ∧ g.2 ≤ nW p) :
    let rs := PrepBank.records p ι κ j seed (val f x)
    let E := HybridBatch.seedEnv p ι κ F j f x bank seed
    let pw := PRF.paramsWord (prfParams k κ ι)
    run (one p pw κ ι t) (st (g::gs) (encodeTuple rs) (encodeTuple (cache h ι κ t order) ++ tail) c acc) =
      st gs (encodeTuple rs) tail c (acc++encodeTuple (order.map fun ab => (HybridBatch.entry E pw t g ab.1 ab.2).1)) := by
  intro rs E pw
  let s := st (g::gs) (encodeTuple rs) (encodeTuple (cache h ι κ t order) ++ tail) c acc
  let C : Fin (nW p) := ⟨p.inputs+1+t,by unfold nW;omega⟩
  let A : Fin (nW p) := ⟨rd p.inputs t g.1,(rd_lt ..).trans C.isLt⟩
  let D : Fin (nW p) := ⟨rd p.inputs t g.2,(rd_lt ..).trans C.isLt⟩
  have hl : rs.length = nW p := by simp [rs,PrepBank.records,PrepBank.length_pack,HybridLayout.wires]
  have hc : p.inputs+1+t < rs.length := hl ▸ C.isLt
  have shape : ∀ r ∈ rs, r.length = PrepBank.bits p κ := PrepBank.bound_pack _ _ _ (HybridLayout.good p ι κ seed _)
  let u := PrepRoute.after s gs (encodeTuple (rs.take C)) (encodeTuple (rs.drop (C+1)))
    (rs.getD A []) (rs.getD D []) (rs.getD C [])
  have h1 : run (PrepRoute.core (PrepBank.bits p κ) (nW p) p.inputs t) s = u :=
    PrepRoute.run_core _ _ _ _ _ _ _ _ hc shape hg (by simp [s,st,keep,ld,updApp])
      (by simp [s,st,keep,ld,updApp]) (by constructor <;> simp [s,st,keep,ld,updApp])
  have hw := run_writes ι κ k j F f x bank seed hs h hb t g order tail u
  change u 3 = _ → u 4 = _ → u 5 = _ → u 35 = _ → u 12=[] → u 20=[] → u 21=[] → u 40=[] → _ at hw
  have gu (i : Fin (nW p)) : rs.getD i [] = _ := PrepRowLaw.get_record ι κ j seed (val f x) i
  specialize hw (by simpa [u,PrepRoute.after] using gu A) (by simpa [u,PrepRoute.after] using gu D)
    (by simpa [u,PrepRoute.after] using gu C) (by simp [u,PrepRoute.after,s,st,keep,ld,updApp])
    (by simp [u,PrepRoute.after,s,st,keep,ld,updApp]) (by simp [u,PrepRoute.after,s,st,keep,ld,updApp])
    (by simp [u,PrepRoute.after,s,st,keep,ld,updApp]) (by simp [u,PrepRoute.after,s,st,keep,ld,updApp])
  change run (one p pw κ ι t) s = _
  rw [one,run_seq,h1,run_seq,hw]
  funext r
  rw [EtMR.run_keepP]
  by_cases hr : r ∈ keep
  · simp only [if_pos hr]
    simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp [PrepJobs.state,u,PrepRoute.after,s,st,keep,ld,updApp,pw,E]
  · simp only [if_neg hr]
    simp only [keep,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨a,b,c,d,e⟩ := hr
    simp [st,keep,ld,updApp,a,b,c,d,e]

theorem run_loop {p : Params} (ι κ k j : ℕ) (F : Word → Word → Word) (f : Circuit) (x bank seed : Word)
    (hs : seed.length = OneShotSeed.count p κ) (h : Word → Word)
    (hb : bank = HostBatch.reply h (κ+1) (HostBatch.points ι p.gates))
    (gs : GateList) (t : ℕ) (ht : t+gs.length ≤ p.gates) (hg : ∀ g ∈ gs, g.1 ≤ nW p ∧ g.2 ≤ nW p) (c acc : Word) :
    let rs := PrepBank.records p ι κ j seed (val f x)
    let E := HybridBatch.seedEnv p ι κ F j f x bank seed
    let pw := PRF.paramsWord (prfParams k κ ι)
    run (loop p pw κ ι t gs.length) (st gs (encodeTuple rs) (encodeTuple (host h ι κ t gs.length)) c acc) =
      st [] (encodeTuple rs) [] c (acc++encodeTuple ((HybridBatch.groups E pw t gs).flatten.map Prod.fst)) := by
  intro rs E pw
  induction gs generalizing t acc with
  | nil => simp [loop,host,HybridBatch.groups,Prog.encodeTuple_nil]
  | cons g gs ih =>
    let z : Fin p.gates := ⟨t,by simp only [List.length_cons] at ht;omega⟩
    have h' := run_one ι κ k j F f x bank seed hs h hb z g gs (encodeTuple (host h ι κ (t+1) gs.length)) c acc
      (hg _ (by simp))
    let rest := encodeTuple (host h ι κ (t+1) gs.length)
    let here := encodeTuple (order.map fun ab => (HybridBatch.entry E pw t g ab.1 ab.2).1)
    change run (one p pw κ ι t) (st (g::gs) (encodeTuple rs) (encodeTuple (cache h ι κ t order) ++ rest) c acc) =
      st gs (encodeTuple rs) rest c (acc++here) at h'
    have hhost : encodeTuple (host h ι κ t (gs.length+1)) = encodeTuple (cache h ι κ t order) ++ rest := by
      simp only [host,List.range'_succ,List.flatMap_cons,GarblePrep.enc_append,rest]
    simp only [List.length_cons,loop,run_seq,hhost]
    rw [h',ih (t+1) (by simp only [List.length_cons] at ht;omega) (fun v hv => hg _ (by simp [hv]))]
    simp [here,HybridBatch.groups,order,GarblePrep.enc_append,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc,z]

def gateBound (p : Params) (pw : Word) (κ ι : ℕ) := 1+(2*(nW p*(2*PrepBank.bits p κ+1))+1)+
  pcount (GateRoute.gate (PrepBank.bits p κ) (nW p))+(3*PrepBank.bits p κ+1)+
    (4*work pw κ ι p.gates+1)+43

theorem cert (p : Params) (pw : Word) (κ ι t m : ℕ) (ht : t+m ≤ p.gates) :
    (loop p pw κ ι t m).LoopFree ∧ (loop p pw κ ι t m).CoinFree ∧
    pcount (loop p pw κ ι t m) ≤ m*gateBound p pw κ ι+1 := by
  induction m generalizing t with
  | zero => exact ⟨trivial,rfl,by simp [loop,pcount,nop]⟩
  | succ m ih =>
    have hi := ih (t+1) (by omega)
    have r := PrepRoute.cert (PrepBank.bits p κ) (nW p) p.inputs t
    have w := PrepJobs.cert pw κ ι p.gates t order
    have hkeep := EtMR.pcount_keepP keep
    have hc := EtMR.cf_keepP keep
    have hn : p.inputs+1+t ≤ nW p := by unfold nW;omega
    have hm := Nat.mul_le_mul_right (2*PrepBank.bits p κ+1) hn
    have h1 : pcount (one p pw κ ι t) ≤ gateBound p pw κ ι := by
      change pcount _+(pcount _+pcount _) ≤ _
      rw [r.2.2];unfold gateBound
      have hw := w.2.2
      change _ ≤ 4*work pw κ ι p.gates+1 at hw
      omega
    exact ⟨⟨⟨r.1,w.1,EtMR.lf_keepP _⟩,hi.1⟩,by simp_all [loop,one,CoinFree,coinFreeB],
      by change pcount (one ..) + pcount (loop ..) ≤ _;rw [Nat.succ_mul];omega⟩

end Foundations.Yao.PrepGates

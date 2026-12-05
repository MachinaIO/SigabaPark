import Definitions.Def_Foundations_AKEPrivateCoins

/-! # AKE1 session processing as a program with one external signing channel
The program generates its own encryption and user-signature keys and relays
only the certified payload on the CA channel. It maintains a local copy of
the signed pairs from the messages it sent and the replies it received. The
simulation theorem identifies this copy with the outer challenger's journal.
-/
namespace Foundations.AKECAProgram
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction

abbrev Client := ProbOracleComp (fun _ : Fin 1 × W => W)

noncomputable def draw {α : Type} {D : PMF α} (localLaw : AKEPrivateCoins.Local D) : Client α :=
  ProbOracleComp.sample (AKEPrivateCoins.sample localLaw)

theorem draw_bind {α β : Type} {D : PMF α} (h : AKEPrivateCoins.Local D) (f : α → Client β)
    (O : Oracle) (j : Journal) :
    ProbOracleComp.runWith O (draw h >>= f) j=D.bind (fun a => ProbOracleComp.runWith O (f a) j) := by
  rw [draw,ProbOracleComp.runWith_sample_bind,AKEPrivateCoins.samples]

noncomputable def certify (g : Config) (u : Public) (log : Journal) : Client (Cert × Journal) := do
  let stamp ← ProbOracleComp.query (0,payload u)
  return (⟨u,stamp⟩,if Signature.IsMsg g.a (payload u) then log++[(payload u,stamp)] else log)

theorem certify_bind {α : Type} (g : Config) (ask : W) (u : Public) (log : Journal)
    (f : Cert × Journal → Client α) :
    ProbOracleComp.runWith (Signature.signOracle g.a g.CA none ask) (certify g u log >>= f) log =
    (issueAt (Signature.signOracle g.a g.CA none ask) u log).bind
      (fun r => ProbOracleComp.runWith (Signature.signOracle g.a g.CA none ask) (f r) r.2) := by
  unfold certify issueAt
  simp only [bind_assoc,pure_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_map]
  by_cases ok : Signature.IsMsg g.a (payload u) <;>
    simp [Signature.signOracle,ok,PMF.bind_map,Function.comp_def]

private theorem keysE (g : Config) : AKEPrivateCoins.Local (PKE.keyGen g.e g.E) := AKEPrivateCoins.two ..
private theorem keysS (g : Config) : AKEPrivateCoins.Local (Signature.keyGen g.s g.S) := AKEPrivateCoins.two ..

noncomputable def process (g : Config) (n : ℕ) (q : Fin 7 × W) (h : Host) : Client (Event × Host) :=
  let s := hide {h.1 with ticks:=h.1.ticks+1}
  if a : q.1=0 then
    if q.2∈ids s ∨ q.2∈s.corrupt then pure (event [],(s,h.2)) else do
      let ek ← draw (keysE g)
      let vk ← draw (keysS g)
      let r ← certify g ⟨q.2,ek.1,vk.1⟩ h.2
      return (event [],({s with users:=⟨r.1,ek.2,vk.2⟩::s.users},r.2))
  else if b : q.1=1 then
    match decodeArgs 3 q.2 with
    | some [id,ek,vk] =>
      if id∈ids s then pure (event [],(s,h.2)) else do
        let r ← certify g ⟨id,ek,vk⟩ h.2
        return (event (certWord r.1),(trace {s with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id]),r.2))
    | _ => pure (event [],(s,h.2))
  else do
    let r ← draw (AKEPrivateCoins.ordinary g n q (hide h.1) a b)
    return (r.1,(r.2,h.2))

theorem process_bind {α : Type} (g : Config) (n : ℕ) (pk ask : W) (q : Fin 7 × W) (h : Host)
    (f : Event × Host → Client α) :
    let O := Signature.signOracle g.a g.CA none ask
    ProbOracleComp.runWith O (process g n q h >>= f) h.2=
      ((external g n pk O).step q h).bind (fun r => ProbOracleComp.runWith O (f r) r.2.2) := by
  dsimp only
  by_cases a : q.1=0
  · simp only [process,external,a,dif_pos,ite_true,reg]
    split
    · simp [pure_bind,PMF.pure_bind]
    · simp only [bind_assoc,pure_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def]
      rw [draw_bind]
      congr 1;funext ek;rw [draw_bind]
      congr 1;funext vk;rw [certify_bind]
  · by_cases b : q.1=1
    · simp only [process,external,dif_neg a,if_neg a,dif_pos b,if_pos b,corruptAt]
      split
      next id ek vk eq =>
        simp only [eq]
        split <;> simp only [bind_assoc,pure_bind,PMF.pure_bind,PMF.bind_map,Function.comp_def]
        rw [certify_bind]
      next => simp
    · simp only [process,external,dif_neg a,if_neg a,dif_neg b,if_neg b,bind_assoc,pure_bind,PMF.bind_map,Function.comp_def];rw [draw_bind]

end Foundations.AKECAProgram

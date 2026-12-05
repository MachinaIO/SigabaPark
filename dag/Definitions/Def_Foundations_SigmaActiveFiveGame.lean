import Definitions.Def_Foundations_SigmaActiveFive

/-! The local bank retains prover sessions while the direct host retains
verifier state. A malformed challenge follows the active ID game's actual
retirement rule, including when the payload has the wrong challenge width. -/
namespace Foundations.SigmaActiveFiveGame
open SigabaNeo Cslib SigmaActiveFive
abbrev Bank := List (Option W)
def tag : Option W → W | none => [] | some w => true::w
theorem tag_inj : Function.Injective tag := by intro a b e;cases a <;> cases b <;> simp_all [tag]
def pack (s : Bank) := encodeTuple (s.map tag)
theorem pack_inj : Function.Injective pack := by
  intro a b e;exact List.map_injective_iff.mpr tag_inj (encodeTuple_injective e)
noncomputable def unpack := Function.invFun pack
theorem decode (t : Bank) : unpack (pack t)=t := Function.leftInverse_invFun pack_inj t
def emptyHost (s : ID.GameState) : ID.GameState := {s with provers:=[]}
def keep (s : ID.GameState) : IDRelayTape.S × ID.GameState := ((s.impersonating,pack s.provers),emptyHost s)
noncomputable def active (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 5 × W) :=
  ID.oracle p I ID.Attack.active vk sk (ID.Attack.active.channels.get q.1,q.2)
noncomputable def localP (p : ID.Params) (I : Impl ID.sig) (sk : W) : Proc := fun o q s =>
  let st : ID.GameState := {impersonating:=s.1,provers:=unpack s.2}
  (active p I [] sk (o.castLE (by decide),q) st).map fun z => (z.1,(z.2.impersonating,pack z.2.provers))

theorem step (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (q : Fin 5 × W)
    (s : ID.GameState) (hs : IDRelayGame.Good s) :
    joint (localP p I sk) (IDRelayGame.replyLimit I M) (SchnorrID.odir p I vk sk) q (keep s)=
      (active p I vk sk q s).map fun r => (r.1,keep r.2) := by
  obtain ⟨i,q⟩ := q
  fin_cases i
  · change ((localP p I sk 0 q _).map _) = _
    simp only [localP,keep,decode,PMF.map_comp,Function.comp_def]
    change ((if _ then (ID.prove1 p I sk).map _ else PMF.pure _) : PMF (W × ID.GameState)).map _=_
    cases h : s.impersonating <;> simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,h,PMF.map_comp,Function.comp_def,keep,emptyHost]
  · change ((localP p I sk 1 q _).map _) = _
    simp only [localP,keep,decode,PMF.map_comp,Function.comp_def]
    cases h : s.impersonating <;> simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,h,PMF.map_comp,Function.comp_def,keep,emptyHost]
    repeat' first | split | simp [PMF.map_comp,Function.comp_def,h]
  all_goals
    have hg : IDRelayGame.Good (emptyHost s) := hs
    apply Eq.trans (IDRelayGame.forward_state p I M vk sk (pack s.provers) _ q (emptyHost s) hg)
    first
    | rfl
    | simp [active,ID.oracle,ID.Attack.active,ID.Attack.channels,IDRelayGame.stored,keep,emptyHost,
        SchnorrID.odir,ID.Attack.direct,ID.mayOpenVerifier,PMF.map_comp,Function.comp_def]
      repeat' first | split | simp [PMF.map_comp,Function.comp_def]
  all_goals simp_all [ID.GameState.attemptPending,PMF.map_comp,Function.comp_def]
  all_goals grind

theorem invariant (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (q : Fin 5 × W)
    (s : ID.GameState) (hs : IDRelayGame.Good s) (r : W × ID.GameState) (hr : r∈(active p I vk sk q s).support) :
    IDRelayGame.Good r.2 := by
  have mem : (r.1,keep r.2)∈((active p I vk sk q s).map fun z => (z.1,keep z.2)).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  rw [←step p I M vk sk q s hs] at mem
  obtain ⟨i,q⟩ := q
  fin_cases i
  all_goals first
    | change _∈((localP p I sk _ q _).map _).support at mem
      obtain ⟨_,_,e⟩ := (PMF.mem_support_map_iff ..).mp mem
      exact (congrArg (fun z : W × IDRelayTape.S × ID.GameState => IDRelayGame.Good z.2.2) e) ▸ hs
    | change _∈((SchnorrID.odir p I vk sk (_,q) (emptyHost s)).map _).support at mem
      obtain ⟨z,hz,e⟩ := (PMF.mem_support_map_iff ..).mp mem
      have goodZ := (IDRelayGame.host p I M vk sk _ q (emptyHost s) hs z hz).1
      exact (congrArg (fun z : W × IDRelayTape.S × ID.GameState => IDRelayGame.Good z.2.2) e) ▸ goodZ

theorem projected (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (A : Machine 5) (w : W) :
    (A.runWith (joint (localP p I sk) (IDRelayGame.replyLimit I M) (SchnorrID.odir p I vk sk)) w (keep {})).map
      (fun r => (r.1,r.2.2.won)) =
    ((A.runWith (active p I vk sk) w {}).map fun r => (r.1,r.2.won)) := by
  have sim := SchnorrID.runWith_stateMap_inv (active p I vk sk) _ keep IDRelayGame.Good
    (fun q s hs => step p I M vk sk q s hs) (fun q s hs z hz => invariant p I M vk sk q s hs z hz)
    (A.machine.runOracle A.time w) {} rfl
  change ((ProbOracleComp.runWith _ _ (keep {})).map _) = _
  rw [sim,PMF.map_comp]
  rfl
end Foundations.SigmaActiveFiveGame

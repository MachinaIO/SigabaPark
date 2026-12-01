import Definitions.Def_Foundations_ThresholdGSPrivateMachine

/-! Single clocked GS reduction taking the ordinary public key at runtime.
Its setup tape produces the full public view. The private forwarding routines
reuse that sample for every answer to the simulated threshold adversary. -/
set_option maxHeartbeats 1400000
namespace Foundations.ThresholdGSCompleteTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib Probability Cslib.Probability.PMF SigabaNeo.Lattices.Algo
open Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull RSAHashStages RSAHashWires ShamirRoot
open ThresholdGSInternalSetup PrimeShamirTapeSchemes
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
abbrev W := List Bool
def vkLen (N w : ℕ) := N*(2*w+1)
def viewLen (N m w b : ℕ) := bytes [vkLen N w,b*m,w]
def pull (N m w b : ℕ) := tuple [.reg 0,.payload (b*m) (.drop (2*vkLen N w+1) (.reg 1))]
noncomputable def stages (w b h : ℕ) : ThresholdGSPrivatePorts.Procs :=
  ![ThresholdGSOracleTape.extract (h+viewLen N m w b),
    (route [ThresholdGSOracleTape.length w,viewLen N m w b] (pull N m w b)).M.andThenLin
      (ThresholdGSLiveSetup.processor (P:=P) p L num w b).M]
noncomputable def machine (w b t h : ℕ) (g : (ZMod P)ˣ) (A : Machine 2) :=
  ThresholdGSPrivateMachine.machine (ThresholdGSInternalSetup.machine p L num w b t g)
    (stages (P:=P) p L num w b h) A (bytes [w]) (max h (ThresholdGSOracleTape.length w))

theorem lengths (w b : ℕ) (g pk : (ZMod P)ˣ) (ys : L → ZMod q) :
    (initial p L num w b g pk ys).length=viewLen N m w b := by
  have len : (encodeTuple ((List.finRange N).map fun i => ThresholdRSAUnitTape.word w (publicShares p L g pk ys i))).length=vkLen N w := by
    simp [GGM.length_encodeTuple',ThresholdRSAUnitTape.word,List.map_map,Function.comp_def,List.map_const',vkLen]
  rw [initial,enc_len]
  simp only [List.map_cons,List.map_nil,pack_length,viewLen]
  rw [len]
  simp [ThresholdRSAUnitTape.word]

theorem post (w b h : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (order : ∀ v : H,v^q=1)
    (g pk : (ZMod P)ˣ) (ys : L → ZMod q) (v : H) (u : Option H) :
    (stages (P:=P) p L num w b h 1).run (encodeTuple [ThresholdGSOracleTape.reply H w v u,initial p L num w b g pk ys])=
    PMF.pure (ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => publicShares p L v z ys i)) := by
  let vk := encodeTuple ((List.finRange N).map fun i => ThresholdRSAUnitTape.word w (publicShares p L g pk ys i))
  let y := pack b (ys ∘ num)
  let key := ThresholdRSAUnitTape.word w pk
  let x := initial p L num w b g pk ys
  let a := ThresholdGSOracleTape.reply H w v u
  have lv : vk.length=vkLen N w := by
    simp [vk,GGM.length_encodeTuple',ThresholdRSAUnitTape.word,List.map_map,Function.comp_def,List.map_const',vkLen]
  have ly : y.length=b*m := pack_length ..
  have lf : (MultiTapeTM.frame vk).length=2*vkLen N w+1 := by rw [MultiTapeTM.length_frame,lv]
  have first : x=MultiTapeTM.frame vk++(MultiTapeTM.frame y++encodeTuple [key]) := rfl
  have extract : payload false (b*m) (x.drop (2*vkLen N w+1))=y := by
    rw [first,←lf,List.drop_left,←ly,payload_frame]
  have rt := route_run _ (pull N m w b) [a,x]
    (by simp [a,x,ThresholdGSOracleTape.reply_len,lengths p L num] :
      [a,x].map List.length=[ThresholdGSOracleTape.length w,viewLen N m w b])
  change (Machine.andThenLin _ _).run _=_
  rw [Machine.run_andThenLin,rt,PMF.pure_bind]
  simpa [pull,eval,extract,a,y] using ThresholdGSLiveSetup.process H p L num w b hw hn hb order v u ys

theorem answers {τ : Type} (w lim : ℕ) (S : ThresholdGSPrivatePorts.Procs) (x : W)
    (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H)) (render : H → Option H → W)
    (pass : ∀ c st r,r∈(E c st).support → (S 0).run (encodeTuple [r.1.take lim,x])=PMF.pure r.1)
    (answer : ∀ v u,(S 1).run (encodeTuple [(ThresholdGSOracleTape.reply H w v u).take lim,x])=PMF.pure (render v u)) :
    ThresholdGSPrivatePorts.respond S lim (ThresholdGSOracleTape.host H E D (ThresholdGSOracleTape.reply H w)) x=
      ThresholdGSOracleTape.host H E D render := by
  funext z st
  rcases z with ⟨i,c⟩
  fin_cases i
  · change ((E c st).bind fun r => ((S 0).run (encodeTuple [r.1.take lim,x])).map (fun z => (z,r.2)))=E c st
    conv_rhs => rw [←PMF.bind_pure (E c st)]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    rw [pass c st r hr,PMF.pure_map]
  · change ((D c st).map _).bind _=(D c st).map _
    rw [PMF.bind_map]
    conv_rhs => rw [←PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext r
    rcases r with ⟨⟨v,u⟩,st'⟩
    change ((S 1).run _).map _=_
    rw [answer v u,PMF.pure_map]
    rfl

theorem game {τ : Type} (w b t h : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (g pk : H) (hL : L.card=p.threshold) (a : ZMod q)
    (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Option H)) (A : Machine 2) (s : τ)
    (bounded : ∀ c st v,v∈(E c st).support → v.1.length≤h) :
    CloseTo ((machine p L num w b t h g.val A).runWith (ThresholdGSOracleTape.host H E D
      (ThresholdGSOracleTape.reply H w)) (encodeTuple [ThresholdRSAUnitTape.word w pk.val]) s)
      ((uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let ys := fun j : L => Shamir.share p r a j
        A.runWith (ThresholdGSOracleTape.host H E D (fun v u => ThresholdGSVectorGame.serialize H w
          (fun i => u.map fun z => publicShares p L v z ys i))) (initial p L num w b g.val pk.val ys) s)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  let O := ThresholdGSOracleTape.host H E D (ThresholdGSOracleTape.reply H w)
  let lim := max h (ThresholdGSOracleTape.length w)
  let S := stages (P:=P) p L num w b h
  let next := fun x : W => A.runWith (ThresholdGSPrivatePorts.respond S lim O x) x s
  have fit : (encodeTuple [ThresholdRSAUnitTape.word w pk.val]).length=bytes [w] := by
    rw [enc_len];simp [ThresholdRSAUnitTape.word]
  rw [machine,ThresholdGSPrivateMachine.run _ _ _ _ _ _ _ fit]
  have close := ThresholdGSSetupPrecision.close p L num w b t hw hn hb g.val pk.val (congrArg Subtype.val (order g)) hL a next
  simp only [PMF.bind_map,Function.comp_def] at close
  have respond (ys : L → ZMod q) :
      ThresholdGSPrivatePorts.respond S lim O (initial p L num w b g.val pk.val ys)=
      ThresholdGSOracleTape.host H E D (fun v u => ThresholdGSVectorGame.serialize H w
          (fun i => u.map fun z => publicShares p L v z ys i)) := by
    let x := initial p L num w b g.val pk.val ys
    apply answers H w lim S x E D
    · intro c st r hr
      have hl := bounded c st r hr
      rw [List.take_of_length_le (hl.trans (le_max_left ..))]
      exact ThresholdGSOracleTape.extract_run (h+viewLen N m w b) _ _ (by omega)
        ((lengths p L num w b g.val pk.val ys).le.trans (Nat.le_add_left ..))
    · intro v u
      have hl : (ThresholdGSOracleTape.reply H w v u).length≤lim := (ThresholdGSOracleTape.reply_len ..).le.trans (le_max_right ..)
      rw [List.take_of_length_le hl]
      exact post H p L num w b h hw hn hb order g.val pk.val ys v u
  simpa only [next,respond] using close

end Foundations.ThresholdGSCompleteTape

import Definitions.Def_Foundations_HashOffsetGame

/-! # A composed Foundations UHF implementation for additive binary masks
A uniform composite key contains an ordinary hash key followed by the mask.
The preparer passes the original key and message to the caller's hash and carries
the mask past that call. The final stage outputs one framed canonical digest. -/
namespace Foundations.HashOffsetImpl
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM ElGamalM HashOffsetTape
abbrev target (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) : UHF.BoundParams := ⟨k+n,lens,n,ε⟩
abbrev source := HashOffsetGame.params

def pre (k N : ℕ) (b : W) : Prog 42 :=
  rdL 0 39 (N+1) [1,2,3] ⨾ mvL 4 2 k ⨾ putW 5 b ⨾ frmL 6 N [5,4,3] ⨾ frmL 41 (8*N+8) [6,2]

theorem pre_shape (k N : ℕ) (b : W) : (pre k N b).LoopFree ∧ (pre k N b).CoinFree :=
  ⟨⟨lf_rdL ..,lf_mvL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..)
      (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))⟩

theorem pre_run (k N : ℕ) (a b key y m : W) (hk : key.length=k)
    (ha : a.length ≤ N) (hb : b.length ≤ N) (hy : (key++y).length ≤ N) (hm : m.length ≤ N) :
    (pre k N b).run (inputStore 0 (encodeTuple [a,key++y,m])) 41 =
      encodeTuple [encodeTuple [b,key,m],y] := by
  have kle : k ≤ N := by simp at hy; omega
  have hx : (key++y).take k = key := by simp [←hk]
  have ht : (key++y).drop k = y := by simp [←hk]
  rw [pre,run_seq,run_rdL_input [1,2,3] (by unfold Reserved; decide) (N+1) [a,key++y,m] rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> omega)
    _ (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0]),run_seq,run_mvL (by decide : (4 : Fin 42) ≠ 2),
    run_seq,run_putW,run_seq]
  rw [run_frmL_full 6 N [5,4,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,hx] <;> omega)]
  rw [run_frmL 41 (8*N+8) [6,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,GGM.length_encodeTuple',ht,hx] <;> simp at hy <;> omega)]
  simp [ld,updApp,clrL,ht,hx]

noncomputable def finish (n N : ℕ) :=
  (HashOffsetTape.machine n N).andThenLin (boundedM (frmL 41 n [0]) n)

theorem finish_run (n N : ℕ) (u y : W) (hu : u.length ≤ N) (hy : y.length ≤ N) :
    (finish n N).run (encodeTuple [u,y]) = PMF.pure (encodeTuple [CarterWegman.addTag n u y]) := by
  let t := CarterWegman.addTag n u y
  have ht : t.length = n := CarterWegman.length_addTag .. 
  rw [finish,Machine.run_andThenLin,run_mask n N u y hu hy,PMF.pure_bind,
    run_boundedM _ (lf_frmL ..) (cf_frmL ..)]
  change PMF.pure ((frmL 41 n [0]).run (inputStore 0 (t.take (n+1))) 41) = _
  rw [List.take_of_length_le (by omega),run_frmL _ _ _ _ (by decide) (by decide)
    (by intro i hi; simp at hi; subst i; simp [inputStore,ht])]
  simp [inputStore,t]

def limit (k n : ℕ) (a b : W) (lens : Finset ℕ) (T : ℕ) :=
  8*(k+n+a.length+b.length+lens.sup id+T+1)+8

noncomputable def impl (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig) : Impl UHF.sig :=
  let M := I.machine UHF.Alg.hash
  let a := UHF.boundParamsWord (target k n lens ε)
  let b := UHF.dufParamsWord (source k lens n ε)
  let N := limit k n a b lens M.time
  { machine := fun _ => Carry.carry (boundedM (pre k N b) N) (HashAuthMachine.decoded M)
      (finish n N) (32*N+32)
    deterministic := by
      intro _ _
      exact Carry.deterministic_carry _ _ _ _ (deterministic_boundedM _ (pre_shape ..).2 _)
        (Carry.deterministic_andThenLin _ _ (I.deterministic _ rfl) (deterministic_boundedM _ (cf_dec1P ..) _))
        (Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (HashOffsetTape.shape ..).2 _)
          (deterministic_boundedM _ (cf_frmL ..) _)) }

theorem law (k n : ℕ) (lens : Finset ℕ) (ε : ℚ) (I : Impl UHF.sig)
    (key y m : W) (hk : key.length=k) (hy : y.length=n) (hm : UHF.IsMsg lens m) :
    UHF.hash (impl k n lens ε I) (UHF.boundParamsWord (target k n lens ε)) (key++y) m =
      (UHF.hash I (UHF.dufParamsWord (source k lens n ε)) key m).map
        (fun u => CarterWegman.addTag n u y) := by
  let M := I.machine UHF.Alg.hash
  let a := UHF.boundParamsWord (target k n lens ε)
  let b := UHF.dufParamsWord (source k lens n ε)
  let N := limit k n a b lens M.time
  have hN : N = 8*(k+n+a.length+b.length+lens.sup id+M.time+1)+8 := rfl
  have hl : m.length ≤ lens.sup id := Finset.le_sup (f := id) hm
  let c := encodeTuple [b,key,m]
  let arg := encodeTuple [a,key++y,m]
  have harg : arg.length ≤ N := by simp [arg,GGM.length_encodeTuple']; omega
  have hc : (encodeTuple [c,y]).length ≤ 32*N+32 := by simp [c,GGM.length_encodeTuple']; omega
  have hpre : (boundedM (pre k N b) N).run arg = PMF.pure (encodeTuple [c,y]) := by
    rw [run_boundedM _ (pre_shape ..).1 (pre_shape ..).2,List.take_of_length_le (by omega)]
    exact congrArg PMF.pure (pre_run k N a b key y m hk (by omega) (by omega) (by simp; omega) (by omega))
  unfold UHF.hash
  rw [Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  change ((Carry.carry (boundedM (pre k N b) N) (HashAuthMachine.decoded M) (finish n N) (32*N+32)).run arg).map _ = _
  rw [Carry.run_carry_tuple _ _ _ _ arg c [y] hpre hc,HashAuthMachine.run_decoded,PMF.bind_map,PMF.map_bind,PMF.map_comp,
    ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hu := (length_dec1_le w).trans (length_le_time_of_mem M c w hw)
  simp [finish_run n N _ y (by omega : (StreamCipher.dec1 w).length ≤ N) (by omega),
    Function.comp_def,PRFMAC.dec1_encodeTuple_single]

end Foundations.HashOffsetImpl

import Definitions.Def_Foundations_CramerShoup_RedAETrace

/-! # Typed AE query transitions and their physical state representation -/
namespace Foundations.CSM.AEChannels
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace QueryState CramerShoup AETrace DecDispatch
variable (C : Comp)
noncomputable def updated (s : Data) (x a : Word) :=
  ReturnEnc.update s (EncArgs.mark s (CPACipher.lorPair C.pC false x)) (a.take (Te C))
noncomputable def enc (p : Seed) (b : Bool) (k x : Word) (cs : Hist) :=
  (host C b k (0,x) cs).map fun z => ((updated C (state C p cs) x z.1).1,z.2)
noncomputable def dec (p : Seed) (b : Bool) (k x : Word) (cs : Hist) :=
  let s := state C p cs
  let g := LocalDecrypt.gate C s x
  let rep := seen s x
  (dqL C p.α p.r p.β p.γ x).bind fun d =>
    (host C b k (1,request C g rep x) cs).map fun z =>
      (if action g rep = [] then fallback rep d else z.1.take (Sz C),z.2)
noncomputable def oracle (p : Seed) (b : Bool) (k : Word) : Fin 2 × Word → StateT Hist PMF Word :=
  fun (op,q) => if op = PKE.encOp then enc C p b k (LogOracle.clip C q) else dec C p b k (LogOracle.clip C q)

theorem update (p : Seed) (b : Bool) (k x : Word) (cs : Hist) (t : ℕ) (v : Valid C true t p)
    (z : Word × Hist) (hz : z ∈ (host C b k (0,x) cs).support) :
    (updated C (state C p cs) x z.1).2 = state C p z.2 := by
  let s := state C p cs
  have adm := ForwardHistory.admission C b x
  have ht := tag_eq C true t p (log C p cs) v
  change s.tag = tag C p at ht
  cases cs with
  | nil =>
    cases hm : CPACipher.lorPair C.pC b x with
    | none =>
      simp [host,AE.ccaOracle,hm] at hz; subst z
      simp [updated,EncArgs.mark,ReturnEnc.update,adm,hm]
    | some m =>
      simp [host,AE.ccaOracle,hm,PMF.mem_support_map_iff] at hz; obtain ⟨a,ha,rfl⟩ := hz
      rw [← cipher_raw] at ha; have hb := decoded_length _ _ _ ha; change a.length ≤ Te C at hb
      have he : (state C p []).replay = [] := rfl
      have hn : QueryState.pre (state C p []) ≠ [] := by simp [QueryState.pre,encodeTuple_cons,MultiTapeTM.frame]
      simp only [updated,EncArgs.mark,he,adm,hm,Option.isSome_some,Bool.true_eq,ite_true,ReturnEnc.update,
        hn,ite_false,List.take_of_length_le hb,true_and]
      have ew : QueryState.pre (state C p []) ++ MultiTapeTM.frame a = wrap C p a := by
        simp [QueryState.pre,show (state C p []).tag = tag C p from ht,wrap,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
        rfl
      rw [ew]; rfl
  | cons c l =>
    simp [host,AE.ccaOracle] at hz; subst z
    have he : (state C p (c::l)).replay ≠ [] := by change wrap C p c ≠ []; simp [wrap,encodeTuple_cons,MultiTapeTM.frame]
    simp [updated,EncArgs.mark,ReturnEnc.update,he]

theorem preserve (p : Seed) (b : Bool) (k : Word) (q : Fin 2 × Word) (cs : Hist) (hc : good C cs)
    (a : Word) (cs' : Hist) (h : (a,cs') ∈ (oracle C p b k q cs).support) : good C cs' := by
  rcases q with ⟨op,q⟩; by_cases hop : op = PKE.encOp
  · simp only [oracle,hop,ite_true] at h; unfold enc at h; rw [PMF.mem_support_map_iff] at h; obtain ⟨z,hz,e⟩ := h
    exact (show z.2 = cs' from congrArg Prod.snd e) ▸ host_good C b k _ _ cs hc z hz
  · simp only [oracle,hop,ite_false] at h; unfold dec at h; rw [PMF.mem_support_bind_iff] at h; obtain ⟨d,_,h⟩ := h
    rw [PMF.mem_support_map_iff] at h; obtain ⟨z,hz,e⟩ := h
    exact (show z.2 = cs' from congrArg Prod.snd e) ▸ host_good C b k _ _ cs hc z hz

noncomputable def actual (b : Bool) (k : Word) (t : ℕ) : Fin 2 × Word → StateT (Word × Hist) PMF Word :=
  fun (i,q) => Installed.oracle RedTables.ae C t (host C b k) (i.castSucc.castSucc,q)

theorem physical (p : Seed) (b : Bool) (k : Word) (t : ℕ) (v : Valid C true t p)
    (q : Fin 2 × Word) (cs : Hist) (hc : good C cs) :
    (oracle C p b k q cs).map (fun z => (z.1,repr C p z.2)) = actual C b k t q (repr C p cs) := by
  rcases q with ⟨op,q⟩; fin_cases op
  · have h := InstalledEnc.run C (host C b k) t (state C p cs) q cs
      (SeedTrace.fits C true t p _ v (AETrace.fits C p cs hc)) v.dom
    apply Eq.trans _ h.symm
    change ((enc C p b k (LogOracle.clip C q) cs).map _) = _
    simp only [enc,PMF.map_comp,Function.comp_def]
    apply Cslib.Probability.PMF.map_congr_on_support; intro z hz
    have eq := update C p b k _ cs t v z hz
    change (_,packet true (state C p z.2),z.2) = (_,packet true (updated C (state C p cs) _ z.1).2,z.2)
    rw [eq]; rfl
  · have h := InstalledDec.run C (host C b k) t p (log C p cs) v (AETrace.fits C p cs hc) q cs
    apply Eq.trans _ h.symm
    change ((dec C p b k (LogOracle.clip C q) cs).map _) = _
    simp only [dec,PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg; funext d
    apply Cslib.Probability.PMF.map_congr_on_support; rintro ⟨a,cs'⟩ ha
    have he : cs' = cs := by
      change (_,_) ∈ (AE.ccaOracle _ _ true b k (1,_) cs).support at ha
      unfold AE.ccaOracle at ha; simp only [show (1 : Fin 2) ≠ 0 from by decide,ite_false] at ha
      split at ha
      · rw [PMF.mem_support_pure_iff] at ha; exact congrArg Prod.snd ha
      · rw [PMF.mem_support_map_iff] at ha; obtain ⟨_,_,eq⟩ := ha; exact (congrArg Prod.snd eq).symm
    subst cs'; rfl

end Foundations.CSM.AEChannels

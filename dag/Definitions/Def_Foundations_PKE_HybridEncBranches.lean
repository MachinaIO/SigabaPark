import Definitions.Def_Foundations_PKE_HybridEncPrep

/-! # The two successful encryption paths

Both paths write the resulting ciphertext on the answer tape and serialize the
same history update. The machine path samples the actual encryption program.
The query path takes a bounded reply from the single-challenge host.
-/

namespace Foundations.PKE.HybridRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM EtMR

def postReply (W : ℕ) (i : Fin 42) : Prog 42 := .prim (.copy 1 i) ⨾ saveReply W

theorem postReply_lf (W : ℕ) (i : Fin 42) : (postReply W i).LoopFree := ⟨trivial,saveReply_lf _⟩

theorem postReply_cf (W : ℕ) (i : Fin 42) : (postReply W i).CoinFree := cf_seq2 rfl (saveReply_cf _)

def replyStore (M : Machine) (j : ℕ) (s : Private) (w c : List Bool) :=
  G M w (lv c (stateWord j (s.1,s.2 ++ [c])))

theorem atPost (p : Params) (impl : Impl sig) (A : Machine 2) (j B : ℕ) (M : Machine)
    (s : Private) (hs : bounded p impl A.time s) (w : List Bool) (i : Fin 42) (v : Store 42)
    (hv : Fits v (fun _ => B)) (h2 : v 2 = stateWord j s) (hc : (v i).length ≤ cost impl + 1) :
    let P := postReply (fieldCap p impl A j) i
    AtStore (viewM M P) (timeBoundT P (fun _ => B)) (G M w v) (pure (replyStore M j s w (v i))) := by
  dsimp only
  have h := atView M (postReply (fieldCap p impl A j) i) (postReply_lf ..) (postReply_cf ..) B w v hv
  simp only [postReply,run_seq,run_prim,Prim.apply] at h
  rw [run_saveReply p impl A j s hs _ (by simpa using h2) (by simpa using hc),Function.update_self] at h
  exact h

noncomputable def drawLocal (M : Machine) (I : List Bool) := M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time I

noncomputable def workM (M : Machine) := liftOps (ops' := 2) (machPhase M (HashSignS.ePad M M le_rfl))

theorem atWork (M : Machine) (w st I : List Bool) :
    AtStore (workM M) (machTime M) (G M w (localView st I))
      ((fun r => G M w (Function.update (localView st I) 41 r)) <$>
        ProbOracleComp.sample (drawLocal M I)) := by
  let e := HashSignS.ePad M M le_rfl
  have hb : ∀ i, i ≠ inW M → G M w (localView st I) (e i) = [] := by
    intro i hi
    by_cases ho : i = outW M
    · subst i; simp [e,HashSignS.ePad_outW,localView,lv]
    · apply G_big
      rw [show (e i).val = _ from HashSignS.ePad_other M M le_rfl i hi ho]; omega
  have h := ((srunsMach M e).lift (ops' := 2)) _ hb
  simpa only [workM,drawLocal,AtStore,e,HashSignS.ePad_inW,HashSignS.ePad_outW,G_eW,update_G,localView,Function.update_self,
    ProbOracleComp.sample_map] using h

theorem thenSample {n : ℕ} {U V α : Type} {m : MultiTapePTM n Bool U (Fin 2)}
    {m' : MultiTapePTM n Bool V (Fin 2)} {t t' : ℕ} {s : Store n} (d : ProbComp α)
    (f : α → Store n) (g : Store n → Call (n := n))
    (h : AtStore m t s (f <$> ProbOracleComp.sample d))
    (h' : ∀ x ∈ (ProbComp.eval d).support, AtStore m' t' (f x) (g (f x))) :
    AtStore (m.seq m') (t + t') s (ProbOracleComp.sample d >>= fun x => g (f x)) := by
  have a : SRuns m t (fun v => v = s) (fun _ => f <$> ProbOracleComp.sample d) := by
    rintro _ rfl; exact h
  have b : SRuns m' t' (fun v => ∃ x ∈ (ProbComp.eval d).support, v = f x) g := by
    rintro _ ⟨x,hx,rfl⟩; exact h' x hx
  simpa only [bind_map_left] using a.seq b (by
    intro _ _ y hy
    obtain ⟨x, hx, rfl⟩ := supp_map hy
    exact ⟨x,supp_sample hx,rfl⟩) s rfl

noncomputable def localPath (M : Machine) (W : ℕ) :=
  (workM M).seq (viewM M (postReply W 41))

noncomputable def forwardPath (M : Machine) (W : ℕ) :=
  (queryPhase (0 : Fin 2) (eQ M)).seq (viewM M (postReply W 37))

theorem atLocalPath (p : Params) (impl : Impl sig) (A : Machine 2) (j B : ℕ) (M : Machine)
    (s : Private) (hs : bounded p impl A.time s) (w I : List Bool)
    (hv : Fits (localView (stateWord j s) I) (fun _ => B)) (hB : cost impl + 1 ≤ B)
    (hM : ∀ c ∈ (M.run I).support, c.length ≤ cost impl + 1) :
    let W := fieldCap p impl A j
    AtStore (localPath M W) (machTime M + timeBoundT (postReply W 41) (fun _ => B))
      (G M w (localView (stateWord j s) I))
      ((replyStore M j s w) <$> ProbOracleComp.sample (drawLocal M I)) := by
  let v := localView (stateWord j s) I
  let g : Store (nT M) → Call (n := nT M) := fun z => pure (replyStore M j s w (z (eW M 41)))
  have h := thenSample (drawLocal M I) (fun r => G M w (Function.update v 41 r)) g (atWork M w _ I)
    (m' := viewM M (postReply (fieldCap p impl A j) 41)) (by
      intro c hc
      have hh := hM c hc
      simpa [g] using atPost p impl A j B M s hs w 41 (Function.update v 41 c)
        (fits_upd hv 41 (hh.trans hB)) (by simp [v,localView,lv]) (by simpa using hh))
  simpa [g,localPath,v,bind_pure_comp] using h

theorem atForwardPath (p : Params) (impl : Impl sig) (A : Machine 2) (j B : ℕ) (M : Machine)
    (s : Private) (hs : bounded p impl A.time s) (w : List Bool) (hw : w.length ≤ fieldCap p impl A j)
    (hv : Fits (decView true (stateWord j s) w (cost impl + 1)) (fun _ => B)) (hB : cost impl + 1 ≤ B) :
    let W := fieldCap p impl A j
    let lim := cost impl + 1
    AtStore (forwardPath M W) (queryTime W lim + timeBoundT (postReply W 37) (fun _ => B))
      (G M w (decView true (stateWord j s) w lim))
      ((fun r : List Bool => replyStore M j s w (r.take lim)) <$> ProbOracleComp.query (0,w)) := by
  let v := decView true (stateWord j s) w (cost impl + 1)
  let lim := cost impl + 1
  let g : Store (nT M) → Call (n := nT M) := fun z => pure (replyStore M j s w (z (eW M 37)))
  have hq := atQuery M 0 lim _ w w v (by simp [v,decView,lim]) hw
    (by simp [v,decView,lv]) (by simp [v,decView,lv])
  have h := thenDraw (ProbOracleComp.query (0,w)) (fun r : List Bool => G M w (Function.update v 37 (r.take lim)))
    g hq (m' := viewM M (postReply (fieldCap p impl A j) 37)) (by
      intro r
      have hh := List.length_take_le lim r
      simpa [g] using atPost p impl A j B M s hs w 37 (Function.update v 37 (r.take lim))
        (fits_upd hv 37 (hh.trans hB)) (by simp [v,decView,lv]) (by simpa only [Function.update_self] using hh))
  simpa [g,forwardPath,v,lim,bind_pure_comp] using h

end Foundations.PKE.HybridRelay

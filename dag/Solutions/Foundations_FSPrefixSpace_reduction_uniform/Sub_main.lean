import Definitions.Def_Foundations_FSPrefixSpace

open Foundations SigabaNeo Cslib
open Foundations.FSPrefixSpace Foundations.FSHistorySound Foundations.FiatShamirROMSound Foundations.FSSavedRun Foundations.ROM
open scoped ENNReal

theorem solution  {α} (h : ROM.Params) (P : Split.Prog Port Word α) (j : ℕ) (q : Port)
    (st : ROM.State) (k : Word → Split.Prog Port Word α)
    (mem : Sum.inr (q,st,k) ∈ (pause (O h) P empty j).support) (ok : fresh h q st=true)
    (c : Word) (hc : c.length=h.outLen) :
    (FSCacheTape.given j (room h j)).run (encodeTuple [q.2,FSCacheTape.wire st.table,c]) =
    PMF.pure (encodeTuple [c,FSCacheTape.wire ((q.2,c)::st.table)]) := by
  exact FSPrefixSpace.install h P j q st k mem ok c hc

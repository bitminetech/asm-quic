import Proofs.QuicOnLossTimerPeriodReport
import Proofs.QuicOnLossTimerRISCV64SpaceBack
import Proofs.QuicOnLossTimerRISCV64PeriodFirst

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

theorem PeriodStart.inputs (h : PeriodStart a x s) (e : Loaded load a) (c : Anchored a s)
    {ctx : PTOPeriodUncapped.RISCV64.FullContext}
    (pc : ctx.p = periodCall a s) (map : ctx.map = mapping a s) :
    PTOPeriodUncapped.RISCV64.inputs ctx.toContext = periodWords a.b (original a) x := by
  simp only [PTOPeriodUncapped.RISCV64.inputs,PTOPeriodUncapped.readInputs,pc,map,periodCall,h.index]
  have w0 := c.view.conn e.geometry (off := 2272) (by decide) (by decide)
  have r0 : mappedBytes (mapping a s) (a.b.connection + smoothOffset) 8 =
      wordAt (original a) (a.b.connection + smoothOffset) :=
    (mappedWord (a := a) (s := s) (v := a.b.connection + smoothOffset) w0.fit rfl).trans w0.value
  have w1 := c.view.conn e.geometry (off := 2280) (by decide) (by decide)
  have r1 : mappedBytes (mapping a s) (a.b.connection + varianceOffset) 8 =
      wordAt (original a) (a.b.connection + varianceOffset) :=
    (mappedWord (a := a) (s := s) (v := a.b.connection + varianceOffset) w1.fit rfl).trans w1.value
  have w2 := c.view.conn e.geometry (off := 2096) (by decide) (by decide)
  have r2 : mappedBytes (mapping a s) (a.b.connection + delayOffset) 8 =
      wordAt (original a) (a.b.connection + delayOffset) :=
    (mappedWord (a := a) (s := s) (v := a.b.connection + delayOffset) w2.fit rfl).trans w2.value
  have w3 := c.view.conn e.geometry (off := 2296) (by decide) (by decide)
  have r3 : mappedBytes (mapping a s) (a.b.connection + countOffset) 8 =
      wordAt (original a) (a.b.connection + countOffset) :=
    (mappedWord (a := a) (s := s) (v := a.b.connection + countOffset) w3.fit rfl).trans w3.value
  rw [r0,r1,r2,r3]
  rfl

theorem PeriodStart.execute (h : PeriodStart a x s) (e : Loaded load a)
    (z : PeriodEnv a) (c : Anchored a s) :
    ∃ (ctx : PTOPeriodUncapped.RISCV64.FullContext)
      (out : PTOPeriodUncapped.RISCV64.OutputRAM ctx)
      (es : List PTOPeriodUncapped.Event) (t : PTOPeriodUncapped.RISCV64.BaselineState),
      ctx.p = periodCall a s ∧ ctx.map = mapping a s ∧
      out.physical = a.physical (a.b.work .linuxRV + 8) ∧
      PeriodReport PTOPeriodUncapped.RISCV64.model
        (periodKey .linuxRV a.b (periodWords a.b (original a) x)) ⟨ctx,out,s⟩ es t ∧
      periodRaw (a.b.child .period) (a.b.resume .linuxRV 5) s t.machine := by
  obtain ⟨q,ctx,out,pc,map,phys,entry⟩ := h.grant e z
  let i : PTOPeriodUncapped.RISCV64.BaselineState := ⟨ctx,out,s⟩
  have pv : PTOPeriodUncapped.RISCV64.model.publicView i =
      periodKey .linuxRV a.b (periodWords a.b (original a) x) := by
    change PTOPeriodUncapped.Registered.Public.mk ctx.p.base ctx.p.target _
      (PTOPeriodUncapped.RISCV64.inputs ctx.toContext) none = _
    rw [h.inputs e c pc map,period_key_eq,pc]
    rfl
  obtain ⟨t,r⟩ := period_report (m := PTOPeriodUncapped.RISCV64.model)
    PTOPeriodUncapped.RISCV64.linux_baseline_equal entry pv
  refine ⟨ctx,out,_,t,pc,map,phys,r,PTOPeriodUncapped.RISCV64.fullTrace ctx,?_,?_,?_⟩
  · have run : PTOPeriodUncapped.RISCV64.FetchedFull ctx.p.base s
        (PTOPeriodUncapped.RISCV64.fullTrace ctx) t.machine := r.fetched
    rw [pc] at run
    exact run
  · have ret : t.machine.regs.get? .PC = some ctx.p.target := r.returned.1
    rw [pc] at ret
    exact ret
  · rw [periodResume e]
    have before := periodTraceBefore ctx
    rw [pc] at before
    exact before

end Quic.OnLossTimer.RISCV64

import Proofs.QuicOnLossTimerPeriodReport
import Proofs.QuicOnLossTimerX86SpaceBack
import Proofs.QuicOnLossTimerX86PeriodFirst

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

theorem PeriodStart.inputs (h : PeriodStart a x s) (e : Loaded load a) (c : Anchored a s) :
    PTOPeriodUncapped.X86_64.inputs s = periodWords a.b (original a) x := by
  simp only [PTOPeriodUncapped.X86_64.inputs,PTOPeriodUncapped.readInputs,PTOPeriodUncapped.X86_64.arguments,h.conn,h.arg,h.index]
  have w0 := c.view.conn e.geometry (off := 2272) (by decide) (by decide)
  have r0 : s.mem.readSize .q (a.b.connection + smoothOffset) =
      wordAt (original a) (a.b.connection + smoothOffset) :=
    (read_word s.mem (a.b.connection + smoothOffset) w0.fit).trans w0.value
  have w1 := c.view.conn e.geometry (off := 2280) (by decide) (by decide)
  have r1 : s.mem.readSize .q (a.b.connection + varianceOffset) =
      wordAt (original a) (a.b.connection + varianceOffset) :=
    (read_word s.mem (a.b.connection + varianceOffset) w1.fit).trans w1.value
  have w2 := c.view.conn e.geometry (off := 2096) (by decide) (by decide)
  have r2 : s.mem.readSize .q (a.b.connection + delayOffset) =
      wordAt (original a) (a.b.connection + delayOffset) :=
    (read_word s.mem (a.b.connection + delayOffset) w2.fit).trans w2.value
  have w3 := c.view.conn e.geometry (off := 2296) (by decide) (by decide)
  have r3 : s.mem.readSize .q (a.b.connection + countOffset) =
      wordAt (original a) (a.b.connection + countOffset) :=
    (read_word s.mem (a.b.connection + countOffset) w3.fit).trans w3.value
  rw [r0,r1,r2,r3]
  rfl

theorem PeriodStart.execute (h : PeriodStart a x s) (e : Loaded load a)
    (z : PeriodEnv a) (c : Anchored a s) :
    ∃ (es : List PTOPeriodUncapped.Event) (t : Cpu),
      PeriodReport (PTOPeriodUncapped.X86_64.model (periodOS os))
        (periodKey os.profile a.b (periodWords a.b (original a) x)) s es t ∧
      periodRaw (a.b.child .period) (a.b.resume os.profile 5) s t := by
  obtain ⟨q,_,_,entry⟩ := h.grant e z
  have pv : (PTOPeriodUncapped.X86_64.model (periodOS os)).publicView s =
      periodKey os.profile a.b (periodWords a.b (original a) x) := by
    simp only [PTOPeriodUncapped.X86_64.model,PTOPeriodUncapped.X86_64.arguments,h.pc,h.link,
      h.conn,h.arg,h.out,h.inputs e c,period_key_eq] <;> rw [h.sp]
    cases os <;> rfl
  obtain ⟨t,r⟩ := period_report (m := PTOPeriodUncapped.X86_64.model (periodOS os))
    (period_equal os) entry pv
  refine ⟨_,t,r,PTOPeriodUncapped.X86_64.fullTrace s.rip s,?_,?_,?_⟩
  · rw [← h.pc]
    exact r.fetched
  · exact r.returned.2.2.1.trans h.link
  · rw [periodResume e,← h.pc]
    exact periodTraceBefore _ _

end Quic.OnLossTimer.X86_64

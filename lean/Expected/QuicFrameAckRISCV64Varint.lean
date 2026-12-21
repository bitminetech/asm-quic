import Expected.QuicFrameAckVarint
import Expected.QuicFrameAckRISCV64Platform
import Expected.QuicVgetRISCV64Baseline

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)

/-- Stop on the first visit to the return PC supplied by the caller. -/
def singleReturn (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
  ∃ es, Quic.Vget.RISCV64.Fetched (a.b.child .single) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.regs.get? .PC = some dest

def singleWitness (a : Invocation) (s t : RAMMachine)
    (es : List Quic.Vget.TraceEvent) : Prop :=
  ∃ i : Site .linuxRV, (callSite i).kind = .single ∧
    ∃ c : Quic.Vget.RISCV64.Context,
      c.initial = s ∧ c.mapping = mapping a s ∧ c.footprint = a.footprint ∧
      c.physical = a.physical c.output ∧
      Quic.Vget.RISCV64.LoadedEntry .linux (a.calls i) c ∧
      es = Quic.Vget.RISCV64.expectedTrace c ∧
      Quic.Vget.RISCV64.Fetched c.base s es t ∧
      Quic.Vget.RISCV64.NormalReturn c t ∧ t.mem = Quic.Vget.RISCV64.referenceMemory c ∧
      es.length ≤ Quic.Vget.RISCV64.expectedSteps

def singleChildren (a : Invocation) (rest : Children RAMMachine) :=
  withSingle rest (singleReturn a) (singleWitness a)

end Quic.FrameAck.RISCV64

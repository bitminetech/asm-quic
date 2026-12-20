import Expected.QuicOnClientHelloDecoder
import Expected.QuicOnClientHelloRISCV64Platform
import Expected.QuicRd16RVBaseline

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

/-- Stop on the first visit to the return PC supplied by the caller. -/
def decoderReturn (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
  ∃ es, Quic.Rd16.RISCV64.Fetched (a.b.child .rd16) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.regs.get? .PC = some dest

def decoderWitness (a : Invocation) (s t : RAMMachine)
    (es : List Quic.Rd16.TraceEvent) : Prop :=
  ∃ i : Site .linuxRV, (callSite i).kind = .rd16 ∧
    ∃ c : Quic.Rd16.RISCV64.Context,
      c.p.entry = s ∧ c.map = mapping a s ∧ c.footprint = a.footprint ∧
      c.physical = a.physical c.p.output ∧
      Quic.Rd16.RISCV64.LoadedEntry (a.calls i) ⟨c,s⟩ ∧
      es = Quic.Rd16.RISCV64.expectedTrace c ∧
      Quic.Rd16.RISCV64.Fetched c.p.base s es t ∧
      Quic.Rd16.RISCV64.NormalReturn c t ∧ t.mem = Quic.Rd16.RISCV64.referenceMemory c ∧
      es.length ≤ 10

def decodedChildren (a : Invocation) (rest : Children RAMMachine) :=
  withDecoder rest (decoderReturn a) (decoderWitness a)

end Quic.OnClientHello.RISCV64

import Expected.QuicOnClientHelloByteDecoder
import Expected.QuicOnClientHelloRISCV64Platform
import Expected.QuicRd8RVBaseline

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)

/-- Stop on the first visit to the return PC supplied by the caller. -/
def decoderReturn (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
  ∃ es, Quic.Rd8.RISCV64.Fetched (a.b.child .rd8) s es t ∧
    (∀ event ∈ es, event.1 ≠ dest) ∧ t.regs.get? .PC = some dest

def decoderWitness (a : Invocation) (s t : RAMMachine)
    (es : List Quic.Rd8.TraceEvent) : Prop :=
  ∃ i : Site .linuxRV, (callSite i).kind = .rd8 ∧
    ∃ c : Quic.Rd8.RISCV64.Context,
      c.p.entry = s ∧ c.map = mapping a s ∧ c.footprint = a.footprint ∧
      c.physical = a.physical c.p.output ∧
      Quic.Rd8.RISCV64.LoadedEntry (a.calls i) ⟨c,s⟩ ∧
      es = Quic.Rd8.RISCV64.expectedTrace c ∧
      Quic.Rd8.RISCV64.Fetched c.p.base s es t ∧
      Quic.Rd8.RISCV64.NormalReturn c t ∧ t.mem = Quic.Rd8.RISCV64.referenceMemory c ∧
      es.length ≤ 7

def decodedChildren (a : Invocation) (rest : Children RAMMachine) :=
  withByteDecoder rest (decoderReturn a) (decoderWitness a)

end Quic.OnClientHello.RISCV64.Octet

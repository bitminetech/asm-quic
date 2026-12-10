import Requirements.QuicGet24X86_64
import Models.QuicGet24X86Trace

namespace Quic.Get24.X86_64

open X86

/-- Scoped architectural trace claim. Input contents may differ; the code base,
input, output and stack pointers are public. Physical timing is not modeled. -/
def ScopedTraceExpected : Prop :=
  ∀ (s t : Cpu) (base : Val) (readable writable executable : Val → Prop),
    Entry s base readable writable executable → Entry t base readable writable executable →
    s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
    modeledTrace s = modeledTrace t ∧ (modeledTrace s).length = 10

end Quic.Get24.X86_64

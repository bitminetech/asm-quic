import Expected.QuicLayoutRV

namespace Quic.Layout.RISCV64

open LeanRV64D Quic.Put24.Contract

def SmallExecutionExpected : Prop :=
  ∀ {entry : State} {load : Load .linuxRV},
    Entry load entry → (key entry.context).outputExtent < resultSize →
    ∃ trace t, Fetched entry.machine trace t ∧ trace.length = 5 ∧
      t.mem = entry.machine.mem ∧ t.regs.get? .x10 = some 1 ∧
      t.regs.get? .PC = some (load.actualCall + 4)

def ShortConfigExpected : Prop :=
  ∀ {entry : State} {load : Load .linuxRV},
    Entry load entry → resultSize ≤ (key entry.context).outputExtent →
    (key entry.context).configExtent < configPrefix →
    ∃ trace t, Fetched entry.machine trace t ∧ trace.length = 8 ∧
      t.mem = entry.machine.mem ∧ t.regs.get? .x10 = some 6 ∧
      t.regs.get? .PC = some (load.actualCall + 4)

end Quic.Layout.RISCV64

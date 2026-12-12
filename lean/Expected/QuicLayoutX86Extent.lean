import Expected.QuicLayoutX86

namespace Quic.Layout.X86_64

open X86 Quic.Put24.Contract

def SmallExecutionExpected : Prop :=
  ∀ {os : OS} {load : Load os.profile} {s : Cpu},
    Entry os load s → (key os load s).outputExtent < resultSize →
    ∃ trace t, Fetched load.actualEntry s trace t ∧ trace.length = 4 ∧
      t.mem = s.mem ∧ t.regs.rax = 1 ∧ t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8

def ShortConfigExpected : Prop :=
  ∀ {os : OS} {load : Load os.profile} {s : Cpu},
    Entry os load s → resultSize ≤ (key os load s).outputExtent →
    (key os load s).configExtent < configPrefix →
    ∃ trace t, Fetched load.actualEntry s trace t ∧ trace.length = 6 ∧
      t.mem = s.mem ∧ t.regs.rax = 6 ∧ t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8

end Quic.Layout.X86_64

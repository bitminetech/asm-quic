import Expected.QuicLayoutARM64

namespace Quic.Layout.ARM64

open Arm64 Quic.Put24.Contract

def SmallExecutionExpected : Prop :=
  ∀ {os : OS} {load : Load os.profile} {s : State},
    Entry os load s → (key os load s).outputExtent < resultSize →
    ∃ trace t, Fetched (program load.actualEntry) s trace t ∧ trace.length = 5 ∧
      t.mem = s.mem ∧ configPtr t = 1 ∧ t.pc = load.actualCall + 4

def ShortConfigExpected : Prop :=
  ∀ {os : OS} {load : Load os.profile} {s : State},
    Entry os load s → resultSize ≤ (key os load s).outputExtent →
    (key os load s).configExtent < configPrefix →
    ∃ trace t, Fetched (program load.actualEntry) s trace t ∧ trace.length = 8 ∧
      t.mem = s.mem ∧ configPtr t = 6 ∧ t.pc = load.actualCall + 4

end Quic.Layout.ARM64

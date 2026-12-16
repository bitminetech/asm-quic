import Expected.QuicPTOPeriodLinked

namespace Quic.PhaseStart.Linked

open Quic.PTOPeriod (Word)
open Quic.PTOPeriod.Linked (Profile)

structure Sites where
  timer : Word
  call : Word
  continuation : Word
  pto : Word

def sites : Profile → Sites
  | .linuxArm => ⟨0x25a0e0, 0x25a104, 0x25a108, 0x2519c0⟩
  | .linuxRV => ⟨0x5b510, 0x5b528, 0x5b52c, 0x54120⟩
  | .linuxX86 => ⟨0x24bd70, 0x24bd9e, 0x24bda3, 0x2435c0⟩
  | .macosArm => ⟨0x10001b000, 0x10001b024, 0x10001b028, 0x1000128e0⟩
  | .macosX86 => ⟨0x10001bbf0, 0x10001bc1e, 0x10001bc23, 0x100013440⟩
  | .windowsArm => ⟨0x1400245e0, 0x140024604, 0x140024608, 0x14001bec0⟩
  | .windowsX86 => ⟨0x140026440, 0x14002646e, 0x140026473, 0x14001dc90⟩

/-- Size of the direct call instruction and displacement from its start.
The linked checker independently decodes the captured instruction bytes. -/
def callEncoding : Profile → Word × Word
  | .linuxX86 | .macosX86 | .windowsX86 => (5, -0x87de)
  | .linuxArm | .macosArm | .windowsArm => (4, -0x8744)
  | .linuxRV => (4, -0x7408)

def CallBindingExpected : Prop :=
  ∀ (p : Profile) (slide : Word),
    ((sites p).call + slide) + (callEncoding p).2 = (sites p).pto + slide ∧
    ((sites p).call + slide) + (callEncoding p).1 = (sites p).continuation + slide

end Quic.PhaseStart.Linked

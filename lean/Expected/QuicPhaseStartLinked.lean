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
  | .linuxArm => ⟨0x25a480, 0x25a4a4, 0x25a4a8, 0x251d60⟩
  | .linuxRV => ⟨0x5d970, 0x5d988, 0x5d98c, 0x56580⟩
  | .linuxX86 => ⟨0x24a5f0, 0x24a61e, 0x24a623, 0x241e40⟩
  | .macosArm => ⟨0x10001b330, 0x10001b354, 0x10001b358, 0x100012c10⟩
  | .macosX86 => ⟨0x10001bf70, 0x10001bf9e, 0x10001bfa3, 0x1000137c0⟩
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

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
  | .linuxArm => ⟨0x259510, 0x259534, 0x259538, 0x251560⟩
  | .linuxRV => ⟨0x5d0f0, 0x5d108, 0x5d10c, 0x561c0⟩
  | .linuxX86 => ⟨0x248fe0, 0x24900e, 0x249013, 0x2410f0⟩
  | .macosArm => ⟨0x100019dc0, 0x100019de4, 0x100019de8, 0x100011e10⟩
  | .macosX86 => ⟨0x10001a220, 0x10001a24e, 0x10001a253, 0x100012330⟩
  | .windowsArm => ⟨0x140023070, 0x140023094, 0x140023098, 0x14001b0c0⟩
  | .windowsX86 => ⟨0x1400246f0, 0x14002471e, 0x140024723, 0x14001c800⟩

/-- Size of the direct call instruction and displacement from its start.
The linked checker independently decodes the captured instruction bytes. -/
def callEncoding : Profile → Word × Word
  | .linuxX86 | .macosX86 | .windowsX86 => (5, -0x7f1e)
  | .linuxArm | .macosArm | .windowsArm => (4, -0x7fd4)
  | .linuxRV => (4, -0x6f48)

def CallBindingExpected : Prop :=
  ∀ (p : Profile) (slide : Word),
    ((sites p).call + slide) + (callEncoding p).2 = (sites p).pto + slide ∧
    ((sites p).call + slide) + (callEncoding p).1 = (sites p).continuation + slide

end Quic.PhaseStart.Linked

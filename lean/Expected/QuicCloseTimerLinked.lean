import Expected.QuicPTOPeriodLinked

namespace Quic.CloseTimer.Linked

open Quic.PTOPeriod (Word)
open Quic.PTOPeriod.Linked (Profile)

structure Sites where
  timer : Word
  call : Word
  continuation : Word
  pto : Word

def sites : Profile → Sites
  | .linuxX86   => ⟨0x2436f0, 0x24371b, 0x243720, 0x2435c0⟩
  | .macosX86   => ⟨0x100013570, 0x10001359b, 0x1000135a0, 0x100013440⟩
  | .windowsX86 => ⟨0x14001ddc0, 0x14001ddeb, 0x14001ddf0, 0x14001dc90⟩
  | .linuxArm   => ⟨0x251b40, 0x251b60, 0x251b64, 0x2519c0⟩
  | .macosArm   => ⟨0x100012a60, 0x100012a80, 0x100012a84, 0x1000128e0⟩
  | .windowsArm => ⟨0x14001c040, 0x14001c060, 0x14001c064, 0x14001bec0⟩
  | .linuxRV    => ⟨0x54270, 0x54288, 0x5428c, 0x54120⟩

/-- Size of the direct call instruction and displacement from its start.
The linked checker independently decodes the captured instruction bytes. -/
def callEncoding : Profile → Word × Word
  | .linuxX86 | .macosX86 | .windowsX86 => (5, -0x15b)
  | .linuxArm | .macosArm | .windowsArm => (4, -0x1a0)
  | .linuxRV => (4, -0x168)

def CallBindingExpected : Prop :=
  ∀ (p : Profile) (slide : Word),
    ((sites p).call + slide) + (callEncoding p).2 = (sites p).pto + slide ∧
    ((sites p).call + slide) + (callEncoding p).1 = (sites p).continuation + slide

end Quic.CloseTimer.Linked

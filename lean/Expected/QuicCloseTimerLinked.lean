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
  | .linuxX86   => ⟨0x241f70, 0x241f9b, 0x241fa0, 0x241e40⟩
  | .macosX86   => ⟨0x1000138f0, 0x10001391b, 0x100013920, 0x1000137c0⟩
  | .windowsX86 => ⟨0x14001ddc0, 0x14001ddeb, 0x14001ddf0, 0x14001dc90⟩
  | .linuxArm   => ⟨0x251ee0, 0x251f00, 0x251f04, 0x251d60⟩
  | .macosArm   => ⟨0x100012d90, 0x100012db0, 0x100012db4, 0x100012c10⟩
  | .windowsArm => ⟨0x14001c040, 0x14001c060, 0x14001c064, 0x14001bec0⟩
  | .linuxRV    => ⟨0x566d0, 0x566e8, 0x566ec, 0x56580⟩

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

import Expected.QuicPTOPeriodLinked

namespace Quic.CloseTimer.Linked

open Quic.PTOPeriod
open Quic.PTOPeriod.Linked (Profile)

structure Sites where
  timer : Word
  call : Word
  continuation : Word
  pto : Word

def sites : Profile → Sites
  | .linuxX86   => ⟨0x23ecc0, 0x23eceb, 0x23ecf0, 0x23eb80⟩
  | .macosX86   => ⟨0x100010350, 0x10001037b, 0x100010380, 0x100010210⟩
  | .windowsX86 => ⟨0x14001a640, 0x14001a66b, 0x14001a670, 0x14001a500⟩
  | .linuxArm   => ⟨0x24e990, 0x24e9b0, 0x24e9b4, 0x24e810⟩
  | .macosArm   => ⟨0x10000f6b0, 0x10000f6d0, 0x10000f6d4, 0x10000f530⟩
  | .windowsArm => ⟨0x1400185a0, 0x1400185c0, 0x1400185c4, 0x140018420⟩
  | .linuxRV    => ⟨0x538e0, 0x538f8, 0x538fc, 0x53790⟩

/-- Size of the direct call instruction and displacement from its start.
The linked checker independently decodes the captured instruction bytes. -/
def callEncoding : Profile → Word × Word
  | .linuxX86 | .macosX86 | .windowsX86 => (5, -0x16b)
  | .linuxArm | .macosArm | .windowsArm => (4, -0x1a0)
  | .linuxRV => (4, -0x168)

def CallBindingExpected : Prop :=
  ∀ (p : Profile) (slide : Word),
    ((sites p).call + slide) + (callEncoding p).2 = (sites p).pto + slide ∧
    ((sites p).call + slide) + (callEncoding p).1 = (sites p).continuation + slide

end Quic.CloseTimer.Linked

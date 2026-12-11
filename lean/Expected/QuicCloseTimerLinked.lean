import Expected.QuicPTOPeriodUncappedLinked

namespace Quic.CloseTimer.Linked

open Quic.PTOPeriodUncapped
open Quic.PTOPeriodUncapped.Linked (Profile)

structure Sites where
  timer : Word
  call : Word
  continuation : Word
  pto : Word

def sites : Profile → Sites
  | .linuxX86   => ⟨0x2410c0, 0x2410eb, 0x2410f0, 0x240f90⟩
  | .macosX86   => ⟨0x100012240, 0x10001226b, 0x100012270, 0x100012110⟩
  | .windowsX86 => ⟨0x14001c710, 0x14001c73b, 0x14001c740, 0x14001c5e0⟩
  | .linuxArm   => ⟨0x251700, 0x251720, 0x251724, 0x251580⟩
  | .macosArm   => ⟨0x100011e70, 0x100011e90, 0x100011e94, 0x100011cf0⟩
  | .windowsArm => ⟨0x14001b120, 0x14001b140, 0x14001b144, 0x14001afa0⟩
  | .linuxRV    => ⟨0x562f0, 0x56308, 0x5630c, 0x561a0⟩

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

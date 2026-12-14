import Expected.QuicTlsAppendAligned

namespace Quic.AppendIn

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

-- Link-time coordinates from the seven e854886 linked runners.
def linkedWrapper : Profile → Address
  | .linuxArm => 0x251420
  | .macosArm => 0x1000122d0
  | .windowsArm => 0x14001b580
  | .linuxX86 => 0x2414b0
  | .macosX86 => 0x100012e30
  | .windowsX86 => 0x14001d300
  | .linuxRV => 0x55cb0

def incomingCalls : Profile → List Address
  | .linuxArm => [0x251160, 0x25119c, 0x2512b0, 0x25131c, 0x25134c, 0x2513d8]
  | .macosArm => [0x100012010, 0x10001204c, 0x100012160, 0x1000121cc, 0x1000121fc, 0x100012288]
  | .windowsArm => [0x14001b2c0, 0x14001b2fc, 0x14001b410, 0x14001b47c, 0x14001b4ac, 0x14001b538]
  | .linuxX86 => [0x24115c, 0x2411b1, 0x241310, 0x24139c, 0x2413e4, 0x24147f]
  | .macosX86 => [0x100012adc, 0x100012b31, 0x100012c90, 0x100012d1c, 0x100012d64, 0x100012dff]
  | .windowsX86 => [0x14001cfac, 0x14001d001, 0x14001d160, 0x14001d1ec, 0x14001d234, 0x14001d2cf]
  | .linuxRV => [0x55aa4, 0x55ad4, 0x55b9a, 0x55bec, 0x55c10, 0x55c76]

def otherLeafCall : Profile → Address
  | .linuxArm => 0x24d73c
  | .macosArm => 0x10000e5ec
  | .windowsArm => 0x14001789c
  | .linuxX86 => 0x23d4d7
  | .macosX86 => 0x10000ee57
  | .windowsX86 => 0x140019327
  | .linuxRV => 0x52c62

def tailBytes : Profile → List UInt8
  | .linuxArm => [0x88, 0xee, 0xff, 0x17]
  | .macosArm => [0x88, 0xee, 0xff, 0x17]
  | .windowsArm => [0x88, 0xee, 0xff, 0x17]
  | .linuxX86 => [0xe9, 0xeb, 0xb7, 0xff, 0xff]
  | .macosX86 => [0xe9, 0xeb, 0xb7, 0xff, 0xff]
  | .windowsX86 => [0xe9, 0xeb, 0xb7, 0xff, 0xff]
  | .linuxRV => [0x6f, 0xc0, 0x1f, 0x80]

def tailDisplacement : Profile → Address
  | .linuxArm => -17888
  | .macosArm => -17888
  | .windowsArm => -17888
  | .linuxX86 => -18448
  | .macosX86 => -18448
  | .windowsX86 => -18448
  | .linuxRV => -14336

def linkedLeaf : Profile → Address := Quic.TlsAppend.alignedEntry

def tailLength (p : Profile) : Nat := (tailBytes p).length

end Quic.AppendIn

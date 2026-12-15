import Expected.QuicTlsAppendAligned

namespace Quic.AppendIn

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

-- Link-time coordinates from the seven 4867d11d8dc5204e140325bfa05747e41cba87b1 linked runners.
def linkedWrapper : Profile → Address
  | .linuxArm => 0x251080
  | .macosArm => 0x100011fa0
  | .windowsArm => 0x14001b580
  | .linuxX86 => 0x242c30
  | .macosX86 => 0x100012ab0
  | .windowsX86 => 0x14001d300
  | .linuxRV => 0x53850

def incomingCalls : Profile → List Address
  | .linuxArm => [0x250dc0, 0x250dfc, 0x250f10, 0x250f7c, 0x250fac, 0x251038]
  | .macosArm => [0x100011ce0, 0x100011d1c, 0x100011e30, 0x100011e9c, 0x100011ecc, 0x100011f58]
  | .windowsArm => [0x14001b2c0, 0x14001b2fc, 0x14001b410, 0x14001b47c, 0x14001b4ac, 0x14001b538]
  | .linuxX86 => [0x2428dc, 0x242931, 0x242a90, 0x242b1c, 0x242b64, 0x242bff]
  | .macosX86 => [0x10001275c, 0x1000127b1, 0x100012910, 0x10001299c, 0x1000129e4, 0x100012a7f]
  | .windowsX86 => [0x14001cfac, 0x14001d001, 0x14001d160, 0x14001d1ec, 0x14001d234, 0x14001d2cf]
  | .linuxRV => [0x53644, 0x53674, 0x5373a, 0x5378c, 0x537b0, 0x53816]

def otherLeafCall : Profile → Address
  | .linuxArm => 0x24d39c
  | .macosArm => 0x10000e2bc
  | .windowsArm => 0x14001789c
  | .linuxX86 => 0x23ec57
  | .macosX86 => 0x10000ead7
  | .windowsX86 => 0x140019327
  | .linuxRV => 0x50802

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

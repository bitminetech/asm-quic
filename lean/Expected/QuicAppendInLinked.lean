import Expected.QuicTlsAppendAligned

namespace Quic.AppendIn

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

-- Link-time coordinates from the seven e854886 linked runners.
def linkedWrapper : Profile → Address
  | .linuxArm => 0x251080
  | .macosArm => 0x100011fa0
  | .windowsArm => 0x14001b580
  | .linuxX86 => 0x242c30
  | .macosX86 => 0x100012ab0
  | .windowsX86 => 0x14001d300
  | .linuxRV => 0x53850

def incomingCalls : Profile → List Address
  | .linuxArm => [0x250d98, 0x250dd4, 0x250f08, 0x250f84, 0x250fb4, 0x251040]
  | .macosArm => [0x100011cb8, 0x100011cf4, 0x100011e28, 0x100011ea4, 0x100011ed4, 0x100011f60]
  | .windowsArm => [0x14001b298, 0x14001b2d4, 0x14001b408, 0x14001b484, 0x14001b4b4, 0x14001b540]
  | .linuxX86 => [0x242898, 0x2428ed, 0x242a86, 0x242b20, 0x242b68, 0x242c03]
  | .macosX86 => [0x100012718, 0x10001276d, 0x100012906, 0x1000129a0, 0x1000129e8, 0x100012a83]
  | .windowsX86 => [0x14001cf68, 0x14001cfbd, 0x14001d156, 0x14001d1f0, 0x14001d238, 0x14001d2d3]
  | .linuxRV => [0x5361e, 0x5364e, 0x53730, 0x5378c, 0x537b0, 0x53816]

def otherLeafCall : Profile → Address
  | .linuxArm => 0x24d39c
  | .macosArm => 0x10000e2bc
  | .windowsArm => 0x14001789c
  | .linuxX86 => 0x23ec2e
  | .macosX86 => 0x10000eaae
  | .windowsX86 => 0x1400192fe
  | .linuxRV => 0x507fa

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

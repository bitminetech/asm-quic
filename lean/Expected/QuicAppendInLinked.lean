import Expected.QuicTlsAppendAligned

namespace Quic.AppendIn

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

-- Link-time coordinates from the seven 990577e development runners.
def linkedWrapper : Profile → Address
  | .linuxArm => 0x251350
  | .macosArm => 0x100012200
  | .windowsArm => 0x14001b4b0
  | .linuxX86 => 0x241350
  | .macosX86 => 0x100012cd0
  | .windowsX86 => 0x14001d1a0
  | .linuxRV => 0x55bf0

def incomingCalls : Profile → List Address
  | .linuxArm => [0x251090, 0x2510cc, 0x2511e0, 0x25124c, 0x25127c, 0x251308]
  | .macosArm => [0x100011f40, 0x100011f7c, 0x100012090, 0x1000120fc, 0x10001212c, 0x1000121b8]
  | .windowsArm => [0x14001b1f0, 0x14001b22c, 0x14001b340, 0x14001b3ac, 0x14001b3dc, 0x14001b468]
  | .linuxX86 => [0x240ffc, 0x241051, 0x2411b0, 0x24123c, 0x241284, 0x24131f]
  | .macosX86 => [0x10001297c, 0x1000129d1, 0x100012b30, 0x100012bbc, 0x100012c04, 0x100012c9f]
  | .windowsX86 => [0x14001ce4c, 0x14001cea1, 0x14001d000, 0x14001d08c, 0x14001d0d4, 0x14001d16f]
  | .linuxRV => [0x559e4, 0x55a14, 0x55ada, 0x55b2c, 0x55b50, 0x55bb6]

def otherLeafCall : Profile → Address
  | .linuxArm => 0x24d73c
  | .macosArm => 0x10000e5ec
  | .windowsArm => 0x14001789c
  | .linuxX86 => 0x23d4d7
  | .macosX86 => 0x10000ee57
  | .windowsX86 => 0x140019327
  | .linuxRV => 0x52c62

def tailBytes : Profile → List UInt8
  | .linuxArm => [0xbc, 0xee, 0xff, 0x17]
  | .macosArm => [0xbc, 0xee, 0xff, 0x17]
  | .windowsArm => [0xbc, 0xee, 0xff, 0x17]
  | .linuxX86 => [0xe9, 0x4b, 0xb9, 0xff, 0xff]
  | .macosX86 => [0xe9, 0x4b, 0xb9, 0xff, 0xff]
  | .windowsX86 => [0xe9, 0x4b, 0xb9, 0xff, 0xff]
  | .linuxRV => [0x6f, 0xc0, 0x1f, 0x8c]

def tailDisplacement : Profile → Address
  | .linuxArm => -17680
  | .macosArm => -17680
  | .windowsArm => -17680
  | .linuxX86 => -18096
  | .macosX86 => -18096
  | .windowsX86 => -18096
  | .linuxRV => -14144

def linkedLeaf : Profile → Address := Quic.TlsAppend.alignedEntry

def tailLength (p : Profile) : Nat := (tailBytes p).length

end Quic.AppendIn

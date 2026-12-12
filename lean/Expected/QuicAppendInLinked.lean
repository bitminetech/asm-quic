import Expected.QuicPut24Contract

namespace Quic.AppendIn

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

/-- Link-time coordinates from all seven a594c90 development runners. -/
def linkedWrapper : Profile → Address
  | .linuxArm => 0x2510e0
  | .macosArm => 0x100011d50
  | .windowsArm => 0x14001b000
  | .linuxX86 => 0x240fa0
  | .macosX86 => 0x100012660
  | .windowsX86 => 0x14001cb30
  | .linuxRV => 0x55a50

def incomingCalls : Profile → List Address
  | .linuxArm => [0x250e64, 0x250e94, 0x250f9c, 0x250ffc, 0x251020, 0x2510a0]
  | .macosArm => [0x100011ad4, 0x100011b04, 0x100011c0c, 0x100011c6c, 0x100011c90, 0x100011d10]
  | .windowsArm => [0x14001ad84, 0x14001adb4, 0x14001aebc, 0x14001af1c, 0x14001af40, 0x14001afc0]
  | .linuxX86 => [0x240c9d, 0x240ce3, 0x240e33, 0x240eb0, 0x240ee9, 0x240f72]
  | .macosX86 => [0x10001235d, 0x1000123a3, 0x1000124f3, 0x100012570, 0x1000125a9, 0x100012632]
  | .windowsX86 => [0x14001c82d, 0x14001c873, 0x14001c9c3, 0x14001ca40, 0x14001ca79, 0x14001cb02]
  | .linuxRV => [0x5586c, 0x55894, 0x55952, 0x5599a, 0x559b6, 0x55a14]

def linkedLeaf : Profile → Address
  | .linuxArm => 0x24cc00
  | .macosArm => 0x10000d870
  | .windowsArm => 0x140016b20
  | .linuxX86 => 0x23c920
  | .macosX86 => 0x10000dfe0
  | .windowsX86 => 0x1400184b0
  | .linuxRV => 0x523b0

def otherLeafCall : Profile → Address
  | .linuxArm => 0x24d4e8
  | .macosArm => 0x10000e158
  | .windowsArm => 0x140017408
  | .linuxX86 => 0x23d14a
  | .macosX86 => 0x10000e80a
  | .windowsX86 => 0x140018cda
  | .linuxRV => 0x52b60

def tailBytes : Profile → List UInt8
  | .linuxArm => [0xc8, 0xee, 0xff, 0x17]
  | .macosArm => [0xc8, 0xee, 0xff, 0x17]
  | .windowsArm => [0xc8, 0xee, 0xff, 0x17]
  | .linuxX86 => [0xe9, 0x7b, 0xb9, 0xff, 0xff]
  | .macosX86 => [0xe9, 0x7b, 0xb9, 0xff, 0xff]
  | .windowsX86 => [0xe9, 0x7b, 0xb9, 0xff, 0xff]
  | .linuxRV => [0x6f, 0xc0, 0x1f, 0x96]

def tailLength (p : Profile) : Nat := (tailBytes p).length

def tailDisplacement : Profile → Address
  | .linuxArm | .macosArm | .windowsArm => -17632
  | .linuxX86 | .macosX86 | .windowsX86 => -18048
  | .linuxRV => -13984

end Quic.AppendIn

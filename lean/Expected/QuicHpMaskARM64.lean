import Requirements.QuicHpMask
import Arm64.Trusted.ISA.Semantics

namespace Quic.HpMask.ARM64
open Arm64

def callWord : Profile → BitVec 32
  | .windowsArm64 => 0x97ffdf09
  | _ => 0x940034f9

def words (profile : Profile) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7,
   0xa9046bf9, 0xa90573fb, 0xd10183ff, 0xaa0203f4, 0xf9400029,
   0xf940042a, 0xa9052be9, 0xd280020a, 0xf9000bea, 0xd2800511,
   0xf2a00011, 0xf2c00011, 0xf2e00011, 0xf90003f1, 0xd2800311,
   0xf90007f1, 0xa901ffff, 0xd2800509, 0xf90017e9, 0x910143e1,
   0x910003e2, 0x9100a3e3, callWord profile, 0xb5000060, 0xa9442be9,
   0xa9002a89, 0x910183ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7,
   0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def program (profile : Profile) (base : Address) : Program :=
  .ofWords base (words profile) [] noSyscalls

end Quic.HpMask.ARM64

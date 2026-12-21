import Expected.QuicPacketBuildContract

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def cell (p : Profile) (b : Buffers) (i : Nat) := b.fp p + BitVec.ofNat 64 i

def childSP (p : Profile) (b : Buffers) := b.fp p - BitVec.ofNat 64 p.stack

def sharedOffset : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 0
  | .linuxRV => 112
  | _ => 32

def scratchAt (p : Profile) (b : Buffers) (i : Nat) := cell p b (sharedOffset p + i)

end Quic.PacketBuild.Registered

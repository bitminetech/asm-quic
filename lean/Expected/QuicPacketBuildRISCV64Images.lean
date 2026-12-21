import Expected.QuicPacketBuildRISCV64SpaceImage
import Expected.QuicPacketBuildRISCV64SpaceCall
import Expected.QuicPacketBuildRISCV64ZeroCall
import Expected.QuicPacketBuildRISCV64ZeroImage
import Expected.QuicPacketBuildRISCV64PutCall
import Expected.QuicPacketBuildRISCV64FramesCall
import Expected.QuicPacketBuildRISCV64ABI
import Expected.QuicPacketBuildPublic

noncomputable section
namespace Quic.PacketBuild.RISCV64
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Profile)
open Quic.RISCV64.LinuxRAM
open Quic.RISCV64.WordRAM

structure Images (a : Invocation) (d : FrameMap .linuxRV) where
  space : SpaceImage a
  zero : ZeroImage a
  put : PutImage a
  frames : FramesImage a d

abbrev FrontLog (α : Type) := Sum SpaceLog (Sum ZeroLog (Sum PutLog α))

def frontChildren (a : Invocation) (z : PutImage a) (rest : Children RAMMachine) :=
  spaceChildren a (zeroChildren a (varintChildren a z rest))

def frontCharge {α : Type} (charge : α → Nat) : FrontLog α → Nat :=
  spaceCharge (zeroCharge (varintCharge charge))

abbrev FullLog := FrontLog FramesLog

def fullCharge (p : Profile) : FullLog → Nat :=
  frontCharge (FramesOut.Registered.cost (FramesOut.RISCV64.fullCharge p))

def children {a : Invocation} {d : FrameMap .linuxRV} (img : Images a d) :=
  frontChildren a img.put (framesChildren a d)

def streamSchedule (a : Invocation) := schedule a.b (fun v => mappedBytes (mapping a a.initial) v 8)

end Quic.PacketBuild.RISCV64

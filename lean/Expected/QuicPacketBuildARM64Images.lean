import Expected.QuicPacketBuildARM64SpaceImage
import Expected.QuicPacketBuildARM64SpaceCall
import Expected.QuicPacketBuildARM64ZeroCall
import Expected.QuicPacketBuildARM64PutCall
import Expected.QuicPacketBuildARM64FramesCall
import Expected.QuicPacketBuildARM64ABI
import Expected.QuicPacketBuildPublic

noncomputable section
namespace Quic.PacketBuild.ARM64
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Profile)

variable {os : OS}

structure Images (a : Invocation os) (d : FrameMap os.profile) where
  space : SpaceImage a
  zero : ZeroImage a
  put : PutImage a
  frames : FramesImage a d

abbrev FrontLog (α : Type) := Sum SpaceLog (Sum ZeroLog (Sum PutLog α))

def frontChildren (a : Invocation os) (rest : Children Arm64.State) :=
  spaceChildren a (zeroChildren a (varintChildren a rest))

def frontCharge {α : Type} (charge : α → Nat) : FrontLog α → Nat :=
  spaceCharge (zeroCharge (varintCharge charge))

abbrev FullLog := FrontLog FramesLog

def fullCharge (p : Profile) : FullLog → Nat :=
  frontCharge (FramesOut.Registered.cost (FramesOut.ARM64.fullCharge p))

def children {a : Invocation os} {d : FrameMap os.profile} (_img : Images a d) :=
  frontChildren a (framesChildren a d)

def streamSchedule (a : Invocation os) := schedule a.b a.initial.mem.read64

end Quic.PacketBuild.ARM64

import Expected.QuicPacketBuildX86SpaceImage
import Expected.QuicPacketBuildX86SpaceCall
import Expected.QuicPacketBuildX86ZeroCall
import Expected.QuicPacketBuildX86PutCall
import Expected.QuicPacketBuildX86FramesCall
import Expected.QuicPacketBuildX86ABI
import Expected.QuicPacketBuildPublic

noncomputable section
namespace Quic.PacketBuild.X86_64
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Profile)
open X86

variable {os : OS}

structure Images (a : Invocation os) (d : FrameMap os.profile) where
  space : SpaceImage a
  zero : ZeroImage a
  put : PutImage a
  frames : FramesImage a d

abbrev FrontLog (α : Type) := Sum SpaceLog (Sum ZeroLog (Sum PutLog α))

def frontChildren (a : Invocation os) (rest : Children Cpu) :=
  spaceChildren a (zeroChildren a (varintChildren a rest))

def frontCharge {α : Type} (charge : α → Nat) : FrontLog α → Nat :=
  spaceCharge (zeroCharge (varintCharge charge))

abbrev FullLog := FrontLog FramesLog

def fullCharge (p : Profile) : FullLog → Nat :=
  frontCharge (FramesOut.Registered.cost (FramesOut.X86_64.fullCharge p))

def children {a : Invocation os} {d : FrameMap os.profile} (_img : Images a d) :=
  frontChildren a (framesChildren a d)

def streamSchedule (a : Invocation os) := schedule a.b (a.initial.mem.readSize .q)

end Quic.PacketBuild.X86_64

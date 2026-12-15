import Expected.QuicStreamDropContract
import Expected.QuicStreamDropRxContract

namespace Quic.StreamDrop.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
namespace RX
export Quic.StreamDropRx.Registered (Input Geometry callerBinding releaseLoad stateBytes offsetWord linkMap)
end RX

def rxDelta : Profile → Address
  | .linuxArm | .windowsArm | .macosArm => 144
  | _ => 128

def rxReturn : Profile → Address
  | .linuxArm | .windowsArm | .macosArm => 104
  | .linuxRV => 82
  | _ => 113

def rxWord : Profile → Address
  | .linuxX86 | .windowsX86 | .macosX86 => 8
  | _ => 16

def receiveBuffers (profile : Profile) (p : Buffers) : StreamDropRx.Registered.Buffers :=
  ⟨p.entry + rxDelta profile, p.heapEntry, p.state, p.sp - rxWord profile,
    p.stackBase profile, p.entry + rxReturn profile, p.extent⟩

/-- Both direct calls to the allocator resolve to the same entry, but
    the two call sites have distinct continuations. -/
structure Links (profile : Profile) where
  receiver : Load profile
  release : Load profile

structure Resolved {profile : Profile} (load : Load profile) (p : Buffers)
    (links : Links profile) : Prop where
  rxSlide : links.receiver.slide = load.slide
  entry : links.receiver.linkedEntry = (linkMap profile).rxEntry
  branch : links.receiver.linkedCall = (linkMap profile).receive.site
  heap : RX.releaseLoad links.receiver links.release
  actualHeap : links.release.actualEntry = p.heapEntry

/-- The caller reserves the combined stack. The inner return slot on
    x86-64 belongs to the outer frame, immediately above the inner writes. -/
structure Room (profile : Profile) (p : Buffers) : Prop where
  child : RX.Geometry profile (receiveBuffers profile p)
  frames : (p.stackRead profile).Disjoint ((receiveBuffers profile p).stackWrite profile)
  childCode : (p.stackRead profile).Disjoint ((receiveBuffers profile p).code profile)
  outerCode : (p.code profile).Disjoint ((receiveBuffers profile p).stackRead profile)
  separate : (p.code profile).Disjoint ((receiveBuffers profile p).code profile)
  arguments : p.offsetRegion.Disjoint ((receiveBuffers profile p).stackRead profile)
  returnCode : ¬ ((receiveBuffers profile p).code profile).Contains p.ret
  returnStack : ¬ ((receiveBuffers profile p).stackRead profile).Contains p.ret
  aligned : (p.stackBase profile).toNat % 16 = profile.stack

def untouched (profile : Profile) (p : Buffers) (v : Address) : Prop :=
  ¬ p.stateRegion.Contains v ∧ ¬ (p.stackWrite profile).Contains v ∧
  ¬ ((receiveBuffers profile p).stackWrite profile).Contains v

def InImage (profile : Profile) (p : Buffers) (pc : Address) (width : Nat) :=
  Quic.HeapFree.Registered.inside (p.code profile) pc width ∨
  Quic.HeapFree.Registered.inside (p.callee profile) pc width ∨
  Quic.HeapFree.Registered.inside ((receiveBuffers profile p).code profile) pc width

end Quic.StreamDrop.Registered

import Expected.QuicStreamFrameX86GateCall

namespace Quic.StreamFrame.X86_64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Access)
open X86
open MayElicit.X86Frame

variable {os : OS}

def gateGrant (a : Invocation os) : Access → Address → Prop
  | .fetch => a.executable
  | .read => a.readable
  | .write => a.writable

structure GateCode (base target : Address) (m : Mem) : Prop where
  image : ∀ i : Fin prefixBytes.length,
    m.read (base + BitVec.ofNat 64 i.val) = prefixBytes[i.val].toBitVec
  ringImage : Quic.RingFree.X86_64.memoryImage target m = Quic.RingFree.X86_64.byteImage
  middle : ∀ i : Fin middleBytes.length,
    m.read (base + 38 + BitVec.ofNat 64 i.val) = middleBytes[i.val].toBitVec
  exitImage : ∀ i : Fin exitBytes.length,
    m.read (base + 38 + 109 + BitVec.ofNat 64 i.val) = exitBytes[i.val].toBitVec

structure GateImage (a : Invocation os) (ring : Load os.profile) : Prop where
  binding : GateLoad a.caller ring a.b
  fetch : ∀ i ∈ [MayElicit.Resources.Area.gate,.ring],
    ∀ v, (gateRegion os.profile a.b ring i).Contains v → a.executable v ∧ canonical v = true
  code : ∀ m : Mem, (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes m v.toNat = bytes a.initial.mem v.toNat) → GateCode (a.b.child .admission) ring.actualEntry m

end Quic.StreamFrame.X86_64

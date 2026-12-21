import Expected.QuicMayElicitContract
import Expected.QuicFramesOutRegions
import Expected.QuicFramesOutShared
import Expected.QuicFramesOutVarint

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile Access)
open MayElicit.Resources

inductive GateUse where
  | crypto
  | ping
  deriving DecidableEq

def GateUse.need : GateUse → UInt64
  | .crypto => 1
  | .ping => 0

def gateBase (p : Profile) (b : Buffers) := childSP p b - 64
def gateSpace (_p : Profile) (b : Buffers) := b.sprec

def gateNext (p : Profile) (c : GateUse) : Nat :=
  match c with
  | .crypto => if p.stack = 8 then 666 else if p = .linuxRV then 506 else 612
  | .ping => if p.stack = 8 then 1199 else if p = .linuxRV then 922 else 1112

def gateKey (p : Profile) (b : Buffers) (ring : Load p) (c : GateUse) : Key :=
  ⟨fun
    | .gate => b.child .admission
    | .ring => ring.actualEntry
    | .stack => gateBase p b
    | .conn => b.connection
    | .packet => b.packet + 40
    | .space => gateSpace p b
    | .needs => localPtr p b 48
    | .output => localPtr p b 56,
    b.entry + BitVec.ofNat 64 (gateNext p c)⟩

def gateRegion (p : Profile) (b : Buffers) (ring : Load p) (a : Area) :=
  region p (gateKey p b ring .crypto) a

/-- Only the loader's code mappings and the platform permissions are
    external. Stack placement and all data slices come from the scheduler. -/
structure GateText (p : Profile) (b : Buffers) (ring : Load p) : Prop where
  valid : ∀ a ∈ [Area.gate,.ring], (gateRegion p b ring a).Valid
  protectedStack : ∀ a ∈ [Area.gate,.ring], (b.stack p).Disjoint (gateRegion p b ring a)
  protectedData : ∀ a ∈ [Area.gate,.ring], ∀ v, (gateRegion p b ring a).Contains v → untouched p b v

structure GatePermissions (p : Profile) (b : Buffers) (ring : Load p)
    (grant : Access → Address → Prop) : Prop where
  fetch : ∀ a ∈ [Area.gate,.ring], ∀ v, (gateRegion p b ring a).Contains v → grant .fetch v
  read : ∀ v, Readable p b v → grant .read v
  write : ∀ v, (b.scratch p).Contains v → grant .write v

end Quic.FramesOut.Registered

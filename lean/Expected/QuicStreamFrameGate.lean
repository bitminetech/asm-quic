import Expected.QuicMayElicitContract
import Expected.QuicStreamFrameRegions

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile Access)
open MayElicit.Resources

def gateSite (p : Profile) : Site p := ⟨0,by cases p <;> decide⟩

def gateNext : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 100
  | .linuxRV => 70
  | _ => 74

def gateKey (p : Profile) (b : Buffers) (ring : Load p) : Key :=
  ⟨fun
    | .gate => b.child .admission
    | .ring => ring.actualEntry
    | .stack => b.stackBase p
    | .conn => b.connection
    | .packet => b.packet + 40
    | .space => b.request + 40
    | .needs => localPtr p b 112
    | .output => localPtr p b 120,
    b.entry + BitVec.ofNat 64 (gateNext p)⟩

def gateRegion (p : Profile) (b : Buffers) (ring : Load p) (a : Area) :=
  region p (gateKey p b ring) a

/-- Only the loader's code mappings and the platform permissions are
    external. Stack placement and all data slices come from the writer. -/
structure GateText (p : Profile) (b : Buffers) (ring : Load p) : Prop where
  valid : ∀ a ∈ [Area.gate,.ring], (gateRegion p b ring a).Valid
  protectedStack : ∀ a ∈ [Area.gate,.ring], (b.stack p).Disjoint (gateRegion p b ring a)

structure GatePermissions (p : Profile) (b : Buffers) (ring : Load p)
    (grant : Access → Address → Prop) : Prop where
  fetch : ∀ a ∈ [Area.gate,.ring], ∀ v, (gateRegion p b ring a).Contains v → grant .fetch v
  read : ∀ v, Readable p b v → grant .read v
  write : ∀ v, (b.scratch p).Contains v → grant .write v

end Quic.StreamFrame.Registered

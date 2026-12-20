import Expected.QuicMayElicitContract
import Expected.QuicStreamOutRegions
import Expected.QuicStreamOutIndex

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile Access)
open MayElicit.Resources

def bodyStart (p : Profile) : Nat := if p = .linuxRV then 112 else 0
def localPtr (p : Profile) (b : Buffers) (d : Nat) :=
  b.fp p + BitVec.ofNat 64 (bodyStart p + d)

def gateBase (p : Profile) (b : Buffers) := childSP p b - 64
def gateSpace (p : Profile) (b : Buffers) :=
  if p.stack = 8 then b.fp p + 112 else b.request + 16

def gateNext (p : Profile) (c : Control) : Nat :=
  match c with
  | .reset => if p.stack = 8 then 184 else if p = .linuxRV then 130 else 168
  | .stop => if p.stack = 8 then 470 else if p = .linuxRV then 332 else 432
  | .credit => if p.stack = 8 then 720 else if p = .linuxRV then 510 else 656

def gateKey (p : Profile) (b : Buffers) (ring : Load p) (c : Control) : Key :=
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
  region p (gateKey p b ring .reset) a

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

end Quic.StreamOut.Registered

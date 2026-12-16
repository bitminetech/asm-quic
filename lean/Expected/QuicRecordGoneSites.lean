import Expected.QuicRecordGoneContract
import Expected.QuicSpaceContract

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

def Buffers.output (p : Buffers) (pr : Profile) := p.arg pr + 8

def pnIndex (mem : HeapAlloc.Bytes) (p : Buffers) :=
  BitVec.ofNat 64 (packetSpace (info (stateBytes mem p) (request (requestBytes mem p))))

inductive Site where
  | space | ack | loss
  deriving DecidableEq

def Site.index : Site → Nat
  | .space => 0
  | .ack => 1
  | .loss => 2

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [112,172,192][k.index]?.getD 0
  | .linuxRV => [126,178,196][k.index]?.getD 0
  | _ => [120,209,228][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [2^64-2496,576,768][k.index]?.getD 0
  | .linuxRV => [2^64-2256,544,704][k.index]?.getD 0
  | _ => [2^64-2304,608,784][k.index]?.getD 0

def Site.edge (k : Site) (pr : Profile) : Edge :=
  ((linkMap pr).children[k.index]?.getD (⟨0,[],[]⟩,0)).1

def Site.window (k : Site) (pr : Profile) :=
  (k.edge pr).call ++ (k.edge pr).next

def Site.resume (k : Site) (pr : Profile) := k.offset pr + pr.callLength

structure Children {pr : Profile} (parent : Load pr) where
  load : Site → Load pr
  shared : ∀ k, (load k).slide = parent.slide
  call : ∀ k, (load k).linkedCall = (k.edge pr).site
  destination : ∀ k, (load k).linkedEntry = (linkMap pr).entry + BitVec.ofNat 64 (k.target pr)

def Location {pr : Profile} {l : Load pr} (p : Buffers) (d : Children l)
    (pc link : Option Address) : Option Site → Prop
  | none => ∃ v, pc = some v ∧ (p.code pr).Contains v
  | some k => pc = some (d.load k).actualEntry ∧ link = some (continuation (d.load k))

end Quic.RecordGone.Registered

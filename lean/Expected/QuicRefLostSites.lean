import Expected.QuicRefLostContract
import Expected.QuicSpaceContract

namespace Quic.RefLost.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

inductive Site where
  | space | find | stream
  deriving DecidableEq

def Site.index : Site → Nat
  | .space => 0
  | .find => 1
  | .stream => 2

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [68,216,272][k.index]?.getD 0
  | .linuxRV => [58,178,218][k.index]?.getD 0
  | _ => [54,201,264][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [2^64-3264,384,5984][k.index]?.getD 0
  | .linuxRV => [2^64-2960,304,5120][k.index]?.getD 0
  | _ => [2^64-3088,352,5856][k.index]?.getD 0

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

end Quic.RefLost.Registered

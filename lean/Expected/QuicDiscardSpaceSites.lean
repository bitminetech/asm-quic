import Expected.QuicDiscardSpaceLayout

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

inductive Site where
  | space | records | tx | rx | timer
  deriving DecidableEq

def Site.index : Site → Nat
  | .space => 0
  | .records => 1
  | .tx => 2
  | .rx => 3
  | .timer => 4

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [52,92,112,132,184][k.index]?.getD 0
  | .linuxRV => [42,72,86,100,152][k.index]?.getD 0
  | _ => [35,76,102,128,238][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [2^64-912,1904,2^64-39904,2^64-39904,4752][k.index]?.getD 0
  | .linuxRV => [2^64-848,1696,2^64-33552,2^64-33552,4160][k.index]?.getD 0
  | _ => [2^64-768,1888,2^64-40544,2^64-40544,4816][k.index]?.getD 0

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

end Quic.DiscardSpace.Registered

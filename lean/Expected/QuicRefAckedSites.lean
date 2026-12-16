import Expected.QuicRefAckedContract
import Expected.QuicStreamAckedRaw

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

inductive Site where
  | find | stream | reset
  deriving DecidableEq

def Site.index : Site → Nat
  | .find => 0
  | .stream => 1
  | .reset => 2

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [56,116,132][k.index]?.getD 0
  | .linuxRV => [46,90,102][k.index]?.getD 0
  | _ => [32,96,110][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [576,5680,6320][k.index]?.getD 0
  | .linuxRV => [464,4848,5424][k.index]?.getD 0
  | _ => [528,5600,6160][k.index]?.getD 0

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

end Quic.RefAcked.Registered

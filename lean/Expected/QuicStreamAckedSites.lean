import Expected.QuicStreamAckedContract
import Expected.QuicRangesAddImages

namespace Quic.StreamAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

inductive Site where
  | insert | replace | drain | retry | advance
  deriving DecidableEq

def Site.index : Site → Nat
  | .insert => 0
  | .replace => 1
  | .drain => 2
  | .retry => 3
  | .advance => 4

def addSite (second : Bool) := if second then Site.replace else Site.insert

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [100,176,188,208,224][k.index]?.getD 0
  | .linuxRV => [90,142,150,164,174][k.index]?.getD 0
  | _ => [93,151,166,188,205][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [672,672,256,496,256][k.index]?.getD 0
  | .linuxRV => [592,592,208,432,208][k.index]?.getD 0
  | _ => [576,576,224,432,224][k.index]?.getD 0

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

end Quic.StreamAcked.Registered

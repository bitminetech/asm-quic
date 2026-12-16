import Expected.QuicDetectLossLayout
import Expected.QuicSpaceContract

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

def Buffers.output (p : Buffers) (pr : Profile) := p.arg pr + 8

inductive Site where
  | space | record | retire | congestion | persistent
  deriving DecidableEq

def Site.index : Site → Nat
  | .space => 0
  | .record => 1
  | .retire => 2
  | .congestion => 3
  | .persistent => 4

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [68,252,532,560,580][k.index]?.getD 0
  | .linuxRV => [52,218,442,462,476][k.index]?.getD 0
  | _ => [55,327,626,659,680][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [2^64-4816,2^64-2720,2^64-2320,784,2000][k.index]?.getD 0
  | .linuxRV => [2^64-4272,2^64-2400,2^64-2016,672,1648][k.index]?.getD 0
  | _ => [2^64-4688,2^64-2768,2^64-2384,832,2032][k.index]?.getD 0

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

end Quic.DetectLoss.Registered

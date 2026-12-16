import Expected.QuicHandshakeCompleteLayout

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

inductive Site where
  | discard
  deriving DecidableEq

def Site.index : Site → Nat
  | .discard => 0

def Site.offset (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [100][k.index]?.getD 0
  | .linuxRV => [80][k.index]?.getD 0
  | _ => [74][k.index]?.getD 0

def Site.target (k : Site) : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => [2864][k.index]?.getD 0
  | .linuxRV => [2688][k.index]?.getD 0
  | _ => [2880][k.index]?.getD 0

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

end Quic.HandshakeComplete.Registered

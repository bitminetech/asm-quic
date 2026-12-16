import Proofs.QuicRefAckedLocation
import Expected.QuicStreamResetAckedContract

namespace Quic.RefAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {n : Nat}

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def partOf (pr : Profile) (op : Address × List UInt8) : Bool :=
  let off := (op.1 - (linkMap pr).entry).toNat
  decide (0 < op.2.length ∧ off + op.2.length ≤ (image pr).length ∧
    ∀ i : Fin op.2.length, (image pr)[off+i.val]? = op.2[i.val]?)

def findSite (pr : Profile) :=
  (RefStream.Registered.incoming pr)[0]?.getD ⟨0,[],[],[]⟩

def findBlock (pr : Profile) : Address × List UInt8 :=
  let site := findSite pr
  (site.address - BitVec.ofNat 64 site.setup.length,site.setup ++ site.call ++ site.continuation)

theorem findFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.find.target pr) =
      RefStream.Registered.linkedEntry pr ∧
    (Site.find.edge pr).site = (findSite pr).address ∧
    findSite pr ∈ RefStream.Registered.incoming pr ∧ partOf pr (findBlock pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,List.mem_cons_self,by decide +kernel⟩

theorem streamFacts (pr : Profile) :
    let m := StreamAcked.Registered.linkMap pr
    (linkMap pr).entry + BitVec.ofNat 64 (Site.stream.target pr) = m.entry ∧
    (Site.stream.edge pr).site = m.caller.site ∧
    (m.setup ++ [(m.caller.site,m.caller.call ++ m.caller.next)]).all (partOf pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,by decide +kernel⟩

def resetDelta : Profile → Int
  | .linuxArm | .macosArm | .windowsArm => -0x182c
  | .linuxRV => -0x14ca
  | _ => -0x17a2

def resetWidth : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 4
  | _ => 2

theorem resetFacts (pr : Profile) :
    (resetDelta pr,resetWidth pr) ∈ StreamResetAcked.Registered.incoming pr ∧
    (Site.reset.edge pr).site = (linkMap pr).entry + BitVec.ofNat 64 (Site.reset.target pr) +
      BitVec.ofInt 64 (resetDelta pr) ∧
    (Site.reset.window pr).length = pr.callLength + resetWidth pr := by
  cases pr <;> exact ⟨List.mem_cons_self,rfl,rfl⟩

theorem Children.reset_linked (d : Children l) :
    StreamResetAcked.Registered.LinkedCall pr (d.load .reset) (resetWidth pr) := by
  refine ⟨resetDelta pr,(resetFacts pr).1,?_⟩
  rw [d.call,d.destination]
  exact (resetFacts pr).2.1

end Quic.RefAcked.Registered

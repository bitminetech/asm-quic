import Proofs.QuicRefLostLocation

namespace Quic.RefLost.Registered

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
  (RefStream.Registered.incoming pr)[1]?.getD ⟨0,[],[],[]⟩

def findBlock (pr : Profile) : Address × List UInt8 :=
  let site := findSite pr
  (site.address - BitVec.ofNat 64 site.setup.length,site.setup ++ site.call ++ site.continuation)

theorem findFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.find.target pr) =
      RefStream.Registered.linkedEntry pr ∧
    (Site.find.edge pr).site = (findSite pr).address ∧
    findSite pr ∈ RefStream.Registered.incoming pr ∧ partOf pr (findBlock pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,List.mem_cons_of_mem _ List.mem_cons_self,by decide +kernel⟩

end Quic.RefLost.Registered

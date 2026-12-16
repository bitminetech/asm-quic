import Expected.QuicSpaceImages
import Proofs.QuicRecordGoneBinding
import Proofs.QuicRecordGoneIsolation

namespace Quic.RecordGone.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {n : Nat}

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000


def spaceSite (pr : Profile) :=
  (Space.Registered.incoming pr)[2]?.getD ⟨0,[],[]⟩

def spaceBlock (pr : Profile) : Address × List UInt8 :=
  let q := spaceSite pr
  ((Site.space.edge pr).site,q.call ++ q.continuation)

theorem spaceFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.space.target pr) = Space.Registered.linkedEntry pr ∧
    (Site.space.edge pr).site = Space.Registered.linkedEntry pr + BitVec.ofNat 64 (spaceSite pr).offset ∧
    spaceSite pr ∈ Space.Registered.incoming pr ∧ partOf pr (spaceBlock pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_cons_self,by decide +kernel⟩

theorem Bound.space_linked (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (im : readsImage read p.entry (fetchImage pr))
    (ok : exec (d.load .space).actualCall (spaceBlock pr).2.length) :
    Space.Registered.LinkedCall pr (d.load .space) read exec (p.output pr) := by
  obtain ⟨entry,site,mem,fit⟩ := spaceFacts pr
  obtain ⟨valid,_,st,bytes⟩ := h.covered g .space im _ fit
  have pc : (d.load .space).actualCall = (spaceBlock pr).1 + (d.load .space).slide := by
    rw [(d.load _).callIdentity,d.call];rfl
  refine ⟨(d.destination _).trans entry,spaceSite pr,mem,(d.call _).trans site,?_⟩
  dsimp only
  rw [pc] at ok ⊢
  exact ⟨valid,ok,g.output_separate st,bytes⟩


end Quic.RecordGone.Registered
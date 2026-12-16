import Expected.QuicSpaceImages
import Proofs.QuicRefLostBinding
import Proofs.QuicRefLostIsolation

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {n : Nat}

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000


def spaceSite (pr : Profile) :=
  (Space.Registered.incoming pr)[4]?.getD ⟨0,[],[]⟩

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
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_cons_self,by decide +kernel⟩

theorem Bound.space_linked (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (im : readsImage read p.entry (image pr))
    (ok : exec (d.load .space).actualCall (spaceBlock pr).2.length) :
    Space.Registered.LinkedCall pr (d.load .space) read exec (p.arg pr) := by
  obtain ⟨entry,site,mem,fit⟩ := spaceFacts pr
  obtain ⟨valid,_,st,bytes⟩ := h.covered g .space im _ fit
  have pc : (d.load .space).actualCall = (spaceBlock pr).1 + (d.load .space).slide := by
    rw [(d.load _).callIdentity,d.call];rfl
  refine ⟨(d.destination _).trans entry,spaceSite pr,mem,(d.call _).trans site,?_⟩
  dsimp only
  rw [pc] at ok ⊢
  exact ⟨valid,ok,g.output_separate st,bytes⟩

theorem Geometry.lastScope (g : Geometry pr p) : inside p.input (p.request + 16) 8 :=
  inside_offset g.inputValid (d := 16) (by change 16+8 ≤ 24;decide) (by decide)

theorem Geometry.lastWord (g : Geometry pr p) : (Region.mk (p.request + 16) 8).Valid :=
  Nat.le_trans g.lastScope.2 g.inputValid

theorem Geometry.lastAligned (g : Geometry pr p) : (p.request + 16).toNat % 8 = 0 := by
  have align := g.aligned.2
  rw [BitVec.toNat_add]
  change (p.request.toNat + 16) % 2^64 % 8 = 0
  omega

theorem Geometry.outLast (g : Geometry pr p) :
    (p.output pr).Disjoint ⟨p.request+16,8⟩ := by
  intro v hv hit
  exact g.output_input _ hv ⟨Nat.le_trans g.lastScope.1 hit.1,Nat.lt_of_lt_of_le hit.2 g.lastScope.2⟩

end Quic.RefLost.Registered

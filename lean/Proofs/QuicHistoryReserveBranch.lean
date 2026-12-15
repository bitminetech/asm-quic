import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveSlots

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

def fragment (p : Profile) (c : Child) :=
  (branch p c).instruction ++ (branch p c).continuation

theorem fragmentBounds (p : Profile) (c : Child) :
    p.callLength < (fragment p c).length ∧
    (branch p c).offset + (fragment p c).length ≤ (text p).length := by
  cases p <;> cases c <;> decide +kernel

theorem fragmentSlice (p : Profile) (c : Child) :
    ((text p).drop (branch p c).offset).take (fragment p c).length = fragment p c := by
  cases p <;> cases c <;> decide +kernel

structure Slice (d : Data p) (c : Child) (l : Load p) (read : Address → BitVec 8) : Prop where
  valid : (Region.mk l.actualCall (fragment p c).length).Valid
  ram : d.b.ram.Disjoint ⟨l.actualCall,(fragment p c).length⟩
  stack : (d.b.stack p).Disjoint ⟨l.actualCall,(fragment p c).length⟩
  resume : (d.b.code p).Contains (Offset l.actualCall p.callLength)
  bytes : ∀ i (h : i < (fragment p c).length), read (Offset l.actualCall i) = (fragment p c)[i].toBitVec

variable {read : Address → BitVec 8}

theorem extractFragment (h : Loaded d.b d.load d.allocLoad d.freeLoad read)
    {c : Child} {l : Load p} (same : SameImage d.load c l)
    {now : Address → BitVec 8} (image : Holds now (d.b.code p) (text p)) :
    Slice d c l now := by
  have r := d.valid.loaded _ (List.mem_cons_of_mem _ (List.mem_cons_self :
    d.b.code p ∈ d.b.images p))
  have id := (nestedPC h.origin same).1
  rw [h.pc] at id
  have bound := fragmentBounds p c
  have sub : Within ⟨l.actualCall,(fragment p c).length⟩ (d.b.code p) := by
    rw [id]
    exact inside_offset r.1 (d := (branch p c).offset) (w := (fragment p c).length)
      bound.2 (Nat.zero_lt_of_lt bound.1)
  refine ⟨sub.valid r.1,sub.right r.2.1,sub.right r.2.2.2.1,offset_in r.1 sub bound.1,?_⟩
  intro i hi
  have fit : (branch p c).offset+i < (text p).length := by omega
  have bytes := image.2 _ fit
  rw [id,show Offset (d.b.entry + BitVec.ofNat 64 (branch p c).offset) i =
     Offset (d.b.code p).base ((branch p c).offset+i) by
      simp only [Offset,Buffers.code,BitVec.ofNat_add,BitVec.add_assoc],bytes]
  have eq := List.getElem_of_eq (fragmentSlice p c).symm hi
  simp only [List.getElem_take,List.getElem_drop] at eq
  rw [eq]


end Quic.HistoryReserve.Registered

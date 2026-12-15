import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveSaved

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Bytes readLE Write)
attribute [local irreducible] readLE Write.apply

variable {m₀ m m' data : Bytes} {n i j x : Nat}

theorem Preserves.image (h : Preserves d m₀ m)
    (mem : r ∈ d.b.images p) (hit : r.Contains a) : m a.toNat = m₀ a.toNat := by
  have e := d.valid.loaded _ (List.mem_cons_of_mem _ mem)
  exact h _ (fun z => e.2.1 _ z hit) (fun z => (frameWithin d).left e.2.2.2.1 _ z hit)

theorem Preserves.text (h : Preserves d m₀ m)
    {read now : Address → BitVec 8}
    (entry : EntryBytes d read m₀)
    (before : ∀ a, m₀ a.toNat = UInt8.ofBitVec (read a))
    (after : ∀ a, m a.toNat = UInt8.ofBitVec (now a)) :
    Holds now (d.b.code p) (Registered.text p) := by
  have body := entry.loaded.image
  have mem : d.b.code p ∈ d.b.images p := List.mem_cons_self
  have valid := (d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  refine ⟨body.1,fun i hi => ?_⟩
  have hit : (d.b.code p).Contains (Offset (d.b.code p).base i) :=
    offset_in valid (w := (d.b.code p).size) ⟨Nat.le_refl _,Nat.le_refl _⟩ (by rwa [body.1])
  have eq := h.image mem hit
  rw [after,before,body.2 i hi] at eq
  exact congrArg UInt8.toBitVec eq

theorem slotFits (d : Data p) (hi : i+8 ≤ frameSize p) :
    (slot d.b p i).toNat + 8 ≤ 2^64 :=
  Nat.le_trans (slotWithin d (Nat.le_trans hi (Nat.sub_le _ _))).2 d.valid.frame

theorem savedFits (d : Data p) (hi : i < saveCount p) :
    (savedAt d i).toNat + 8 ≤ 2^64 := slotFits d (saveBound hi).1

theorem frameValid (d : Data p) : (d.b.frame p).Valid := (frameWithin d).valid d.valid.frame

theorem wordAdd (v : Address) (i j : Nat) : Offset (Offset v i) j = Offset v (i+j) := by
  simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem entryConn {read : Address → BitVec 8} (entry : EntryBytes d read m₀)
    (h : Preserves d m₀ m) :
    readLE m d.b.request.toNat 8 = d.a.connection.start :=
  (h.input (a := d.b.request) (w := 8)
    ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩).trans entry.conn

theorem entrySlots {read : Address → BitVec 8} (entry : EntryBytes d read m₀)
    (h : Preserves d m₀ m) :
    readLE m (Offset d.b.request 8).toNat 8 = d.a.requestSlots := by
  have fit : 8+8 ≤ d.b.input.size := Nat.le_refl _
  have hi := inside_offset d.valid.request fit (by decide : 0 < 8)
  refine (h.input hi).trans ?_
  rw [offset_nat d.valid.request fit (by decide : 0 < 8)]
  exact entry.slots


end Quic.HistoryReserve.Registered

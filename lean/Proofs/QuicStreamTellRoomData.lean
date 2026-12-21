import Proofs.QuicStreamTellRoom
import Proofs.QuicStreamTellGate
import Proofs.QuicStreamTellRestore

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamDropRx (readLE_bound)

set_option maxHeartbeats 700000

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {d w : Nat} {xs : List Segment} {tx : List Nat}

theorem Geometry.headerInside (g : Geometry p b) : inside b.list b.actions 24 := by
  simp [inside,Buffers.list,g.header]

theorem Geometry.headerRead (g : Geometry p b) (fit : d+8 ≤ 24) :
    inside b.list (b.actions + BitVec.ofNat 64 d) 8 :=
  subinside g.headerInside (inside_offset (subvalid g.list g.headerInside) fit (by decide))

theorem Geometry.cellNat (g : Geometry p b) (fit : d+8 ≤ frame p) :
    (cell p b d).toNat = (b.fp p).toNat + d :=
  offset_nat g.frameValid fit (by decide)

theorem Geometry.cellAligned (g : Geometry p b) (fit : d+8 ≤ frame p) (al : d % 8 = 0) :
    (cell p b d).toNat % 8 = 0 := by
  rw [g.cellNat fit]
  have := g.fp_aligned
  omega

theorem Geometry.cellApart (g : Geometry p b) (fit : d+8 ≤ frame p) (fit' : w+8 ≤ frame p)
    (far : d+8 ≤ w ∨ w+8 ≤ d) :
    (Region.mk (cell p b d) 8).Disjoint ⟨cell p b w,8⟩ := by
  intro v hv hw
  simp only [Region.Contains,g.cellNat fit,g.cellNat fit'] at hv hw
  omega

theorem Geometry.cellList (g : Geometry p b) (fit : d+8 ≤ frame p) :
    (Region.mk (cell p b d) 8).Disjoint ⟨b.actions,24⟩ := by
  intro v hv hl
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
    v (submem g.headerInside hl) (submem (g.frameRead fit (by decide)) hv)

theorem Geometry.cellCode (g : Geometry p b) (fit : d+8 ≤ frame p) :
    (Region.mk (cell p b d) 8).Disjoint (b.code p) := by
  intro v hv hc
  exact (g.codeProtected hc).2.2.2 (submem (g.frameWord fit (by decide)) hv)

theorem reserveFit (p : Profile) : reserveSlot p + 8 ≤ frame p := by cases p <;> decide
theorem roomFit (p : Profile) : sharedOffset p + 8 ≤ frame p := by cases p <;> decide
theorem roomApart (p : Profile) : sharedOffset p + 8 ≤ reserveSlot p ∨
    reserveSlot p + 8 ≤ sharedOffset p := by cases p <;> decide

theorem Installed.headerWord (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : d+8 ≤ 24) :
    wordAt t (b.actions + BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (readLE m (b.actions.toNat+d) 8) := by
  rw [sameWord g.list (g.headerRead fit) (fun _ h => bank.list g h)]
  have addr : (b.actions + BitVec.ofNat 64 d).toNat = b.actions.toNat+d :=
    offset_nat (subvalid g.list g.headerInside) fit (by decide)
  rw [wordAt,addr]

structure RoomData (p : Profile) (b : Buffers) (m : Bytes) (q : Request) (s : State) : Prop where
  extent : q.extent = b.capacity
  packed : 24 + s.count ≤ b.capacity
  size : (wordAt m b.actions).toNat = b.capacity
  offset : wordAt m (b.actions + 8) = 24
  count : (wordAt m (b.actions + 16)).toNat = s.count
  reserved : (wordAt m (cell p b (reserveSlot p))).toNat = q.reserve

theorem value64 (m : Bytes) (i : Nat) :
    (BitVec.ofNat 64 (readLE m i 8)).toNat = readLE m i 8 := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show readLE m i 8 < 2^64 from readLE_bound m i 8)]

theorem Installed.roomData (bank : Installed p b m t slots) (g : Geometry p b)
    (input : Inputs b m xs tx)
    (saved : (reserveSlot p, BitVec.ofNat 64 (readRequest b m).reserve) ∈ slots) :
    RoomData p b t (readRequest b m) (readState b m xs) := by
  refine ⟨rfl,input.valid.count,?_,?_,?_,?_⟩
  · have h := bank.headerWord g (d := 0) (by decide)
    simp [input.capacity] at h
    rw [h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g.size]
  · have h := bank.headerWord g (d := 8) (by decide)
    rw [input.offset] at h
    exact h
  · dsimp only [readState]
    exact (congrArg BitVec.toNat (bank.headerWord g (d := 16) (by decide))).trans
      (value64 m (b.actions.toNat+16))
  · dsimp only [readRequest] at saved ⊢
    exact (congrArg BitVec.toNat (bank.value _ _ saved)).trans (value64 m (b.request.toNat+16))

end Quic.StreamTell.Registered

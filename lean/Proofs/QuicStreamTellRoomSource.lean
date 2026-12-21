import Proofs.QuicStreamTellRoomData

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

structure RoomSource (b : Buffers) (m : Bytes) (q : Request) (s : State) : Prop where
  extent : q.extent = b.capacity
  packed : 24 + s.count ≤ b.capacity
  size : (wordAt m b.actions).toNat = b.capacity
  offset : wordAt m (b.actions + 8) = 24
  count : (wordAt m (b.actions + 16)).toNat = s.count
  bound : q.reserve < 2^64

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {xs : List Segment} {tx : List Nat} {q : Request} {s : State}

theorem Inputs.source (input : Inputs b m xs tx) (g : Geometry p b) :
    RoomSource b m (readRequest b m) (readState b m xs) := by
  refine ⟨rfl,input.valid.count,?_,?_,?_,?_⟩
  · rw [wordAt,input.capacity,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g.size]
  · have h := (Installed.start _ _ m).headerWord g (d := 8) (by decide)
    rw [input.offset] at h
    exact h
  · dsimp only [readState]
    exact (congrArg BitVec.toNat ((Installed.start _ _ m).headerWord g (d := 16) (by decide))).trans
      (value64 m (b.actions.toNat+16))
  · dsimp only [readRequest]
    exact StreamDropRx.readLE_bound m (b.request.toNat+16) 8

theorem RoomSource.fields (h : RoomSource b m q s) (g : Geometry p b)
    (bank : Installed p b m t slots)
    (saved : (reserveSlot p,BitVec.ofNat 64 q.reserve) ∈ slots) : RoomData p b t q s := by
  refine ⟨h.extent,h.packed,?_,?_,?_,?_⟩
  · rw [sameWord g.list (by simpa using g.headerRead (d := 0) (by decide)) (fun _ hit => bank.list g hit)]
    exact h.size
  · exact (sameWord g.list (g.headerRead (d := 8) (by decide)) (fun _ hit => bank.list g hit)).trans h.offset
  · exact (congrArg BitVec.toNat (sameWord g.list (g.headerRead (d := 16) (by decide))
      (fun _ hit => bank.list g hit))).trans h.count
  · rw [bank.value _ _ saved,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.bound]

end Quic.StreamTell.Registered

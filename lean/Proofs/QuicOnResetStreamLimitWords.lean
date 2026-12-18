import Proofs.QuicOnResetStreamLimitBinding

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.PeerStream.Registered (Agree)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v : Address}

def InputSame (b : Buffers) (mem m : Bytes) :=
  ∀ v : Address, b.input.Contains v → mem v.toNat = m v.toNat

theorem InputSame.read (h : InputSame b mem m) (g : Geometry p b) (d : Nat) (hd : d + 8 ≤ 40) :
    wordAt mem (b.request + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE m (b.request.toNat+d) 8) := by
  have fit : b.request.toNat + 40 ≤ 2^64 := g.event
  unfold wordAt
  have pos : (b.request + BitVec.ofNat 64 d).toNat = b.request.toNat + d :=
    offset_nat (d := d) (w := 8) g.event hd (by decide)
  rw [pos]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  let x := BitVec.ofNat 64 (b.request.toNat + d + i)
  have eq : x.toNat = b.request.toNat + d + i := by
    simp only [x, BitVec.toNat_ofNat]; omega
  have hit : b.input.Contains x := by
    simp only [Buffers.input, Region.Contains, eq]; omega
  rw [← eq]
  exact h x hit

variable (r : Resources b m)

theorem InputSame.connWord (h : InputSame b mem m) (g : Geometry p b) :
    wordAt mem b.request = BitVec.ofNat 64 (conn r) := by
  have eq : readLE m b.request.toNat 8 = conn r := r.peer.owner
  simpa only [BitVec.add_zero, Nat.add_zero,eq] using h.read g 0 (by decide)

theorem InputSame.declaredSize (h : InputSame b mem m) (g : Geometry p b) :
    RxLimits.readRequest (wordAt mem) (limitBuffers r) = declaration r.size := by
  have size := h.read g 24 (by decide)
  have flag := h.read g 32 (by decide)
  rw [r.finalSize] at size
  rw [r.declared] at flag
  change RxLimits.Request.mk (wordAt mem (b.request + 24#64 + 0#64)) (wordAt mem (b.request + 24#64 + 8#64)) = _
  rw [BitVec.add_zero,BitVec.add_assoc,size]
  exact congrArg (RxLimits.Request.mk _) flag

theorem creditWord (g : Geometry p b)
    (same : Agree b.extent (view mem b.state) (resolved r).arena)
    (k d : Nat) (bound : k + d + 8 ≤ b.extent) :
    wordAt mem (RxLimits.address (b.state + BitVec.ofNat 64 k) d) =
      BitVec.ofNat 64 (readLE (resolved r).arena (k+d) 8) := by
  unfold wordAt RxLimits.address
  have pos : (b.state + BitVec.ofNat 64 (k+d)).toNat = b.state.toNat + (k+d) :=
    offset_nat (d := k+d) (w := 8) g.state bound (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,pos,← same.read bound]
  apply congrArg (BitVec.ofNat 64)
  unfold readLE view
  simp only [Nat.add_assoc]

theorem creditState (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    RxLimits.readState (wordAt mem) (limitBuffers r) =
      credit (resolved r).arena (conn r) (resolved r).offset := by
  have a := (connectionBounds r nz).1
  have z := (selected_bounds r nz).1
  have s := creditWord r g same (resolved r).offset
  have c := creditWord r g same (conn r)
  unfold RxLimits.readState credit limitBuffers pointer selected connection
  dsimp only [RxLimits.streamSeenOffset,RxLimits.streamFinalOffset,RxLimits.streamMaxOffset,
    RxLimits.connectionSeenOffset,RxLimits.connectionMaxOffset]
  rw [s 320 (by omega),s 328 (by omega),s 336 (by omega),c 2136 (by omega),c 2128 (by omega)]

end Quic.OnResetStream.Registered

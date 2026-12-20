import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

theorem roomNat (fit : b.start + n ≤ 1184) :
    (b.limit - b.atByte n).toNat = 1184 - (b.start+n) := by
  have eq : b.limit = b.atByte n + BitVec.ofNat 64 (1184 - (b.start+n)) := by
    rw [byteAddr,address,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le fit]
    rfl
  rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem fitsRoom (g : Geometry p b) (fit : b.start + n ≤ 1184) :
    (b.atByte n).toNat < b.limit.toNat ↔ b.start + n < 1184 := by
  rw [g.atByteNat fit,g.limitNat]
  omega

theorem noClose (b : Buffers) (m : Bytes)
    (phase : b.phase = 3) (skip : b.flags &&& 512 = 0 ∨ 1184 - b.start < 24) :
    answer b m = initial b (byteView m) := by
  have hp : (readRequest b m).phase = 3 := phase
  change reference (readRequest b m) _ = _
  rw [reference,if_pos hp,closing]
  apply if_neg
  change ¬(b.flags &&& 512 ≠ 0 ∧ 24 ≤ 1184 - (b.start+0))
  intro h
  exact skip.elim h.1 (fun short => Nat.not_lt_of_ge h.2 short)

end Quic.FramesOut.Registered

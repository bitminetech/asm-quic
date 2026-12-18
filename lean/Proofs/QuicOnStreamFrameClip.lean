import Proofs.QuicOnStreamFrameLimitPost
import Proofs.QuicOnStreamFrameArithmetic

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.PeerStream.Registered (Agree)

variable {p : Profile} {b : Buffers} {m mem : Bytes}
variable (r : Resources b m)

def charged := credited (resolved r) (conn r) r.size
def delivered := readLE (charged r) ((resolved r).offset + 312) 8
def doneWord := BitVec.ofNat 64 (delivered r)
def start := max r.size.offset (delivered r)
def cursor := BitVec.ofNat 64 (start r)
def skipWord := BitVec.ofNat 64 r.size.skip
def shift := skipWord r + (cursor r - first r)

theorem creditOK : creditError r = 0#64 ↔ (creditResult r).decision = .accepted := by
  unfold creditError
  cases (creditResult r).decision <;> decide

theorem doneNat : (doneWord r).toNat = delivered r := by
  rw [doneWord,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (DropSpaceRecords.readBound _ _)

theorem cursorNat : (cursor r).toNat = start r := by
  rw [cursor,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold start
  have := firstNat r
  have := doneNat r
  omega

theorem cursorOfLE (h : delivered r ≤ r.size.offset) : cursor r = first r := by
  rw [cursor,start,Nat.max_eq_left h]; rfl

theorem cursorOfGE (h : r.size.offset ≤ delivered r) : cursor r = doneWord r := by
  rw [cursor,start,Nat.max_eq_right h]; rfl

theorem endNat (small : r.size.stop < StreamRead.streamLimit) :
    (stop r).toNat = r.size.stop := by
  rw [stop,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))

theorem shiftEq : shift r = BitVec.ofNat 64 (r.size.skip + (start r - r.size.offset)) := by
  have h : r.size.offset ≤ start r := Nat.le_max_left _ _
  have eq : start r = start r - r.size.offset + r.size.offset := (Nat.sub_add_cancel h).symm
  unfold shift skipWord cursor first
  rw [BitVec.ofNat_add]
  congr 1
  conv => lhs; arg 1; rw [eq,BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

theorem doneRead (f : Field r 312) (h : CheckedLimits r mem) (ok : creditError r = 0#64) :
    wordAt mem (location r 312) = doneWord r := by
  have same := h.arena
  rw [afterLimits,if_pos ((creditOK r).mp ok)] at same
  have valid := f.scope
  simp only [inside,Buffers.arena,f.pos] at valid
  unfold wordAt doneWord delivered charged
  rw [f.pos,← same.read (k := (resolved r).offset + 312) (w := 8) (by omega)]
  apply congrArg (BitVec.ofNat 64)
  unfold readLE view
  simp only [Nat.add_assoc]

theorem skipRead (g : Geometry p b) (f : InputSame b mem m) :
    wordAt mem (b.request + 32) = skipWord r := by
  have h := f.read g 32 (by decide)
  rw [r.skip] at h
  exact h

end Quic.OnStreamFrame.Registered

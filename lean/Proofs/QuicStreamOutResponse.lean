import Proofs.QuicStreamOutStage

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamFrame.Registered (Effect address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q : State} {job : Transfer} {orig m t u : Bytes} {r : StreamFrame.Result}
    {slots : List (Nat × Address)} {i : Nat}

inductive Reply where
  | failed
  | deferred
  | sent
  deriving DecidableEq

def reply : StreamFrame.Result → Reply
  | .sent _ _ => .sent
  | .deferred => .deferred
  | .invalid | .tooSmall => .failed

theorem sameReply {v : StreamFrame.Request} {x y : StreamFrame.Result}
    (agree : StreamFrame.SameOutput v x y) : reply x = reply y := by cases agree <;> rfl

theorem replyStatus (r : StreamFrame.Result) :
    BitVec.ofNat 64 r.status = 0 ↔ reply r ≠ .failed := by
  cases r <;> simp [reply,StreamFrame.Result.status]

theorem failedStatus (r : StreamFrame.Result) :
    r.status = 0 ↔ reply r ≠ .failed := by cases r <;> simp [reply,StreamFrame.Result.status]

theorem replyAdvance (eq : frameResult b orig q job = r) (ok : r.status = 0) :
    BitVec.ofNat 64 r.report.2 = 0 ↔ reply r = .deferred := by
  cases r with
  | deferred => decide
  | invalid | tooSmall => contradiction
  | sent plan xs =>
    unfold frameResult at eq
    obtain ⟨_,fit,_,_,len,room,_⟩ := StreamFrame.sent eq
    have pos : 0 < xs.length := by rw [len];unfold StreamFrame.overhead;omega
    have bound : xs.length ≤ 1200 :=
      Nat.le_trans room (Nat.le_trans (Nat.sub_le _ _) b.q.roomBound)
    change BitVec.ofNat 64 xs.length = 0 ↔ Reply.sent = .deferred
    constructor
    · intro h
      have same := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at same
      exact (Nat.ne_of_gt pos same).elim
    · intro bad;contradiction

theorem noFrame (stopped : reply r ≠ .sent) : afterFrame b q job r = q := by
  cases r <;> first | contradiction |
    simp [afterFrame,afterGate,emitted,StreamFrame.Result.packet]

theorem frameCursor (r : StreamFrame.Result) :
    b.atByte q.wire.length + BitVec.ofNat 64 r.report.2 =
      b.atByte (afterFrame b q job r).wire.length := by
  have eq : r.report.2 = (emitted r).length := by cases r <;> rfl
  rw [eq,show (afterFrame b q job r).wire = q.wire ++ emitted r by rfl,List.length_append]
  exact atByte_add b _ _

theorem Geometry.reportRead (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 80) :
    reads p b (localPtr p b d) 8 :=
  .inr (.inr (.inr (g.localInside (off := d) fit (by decide))))

theorem Geometry.reportValid (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 80) :
    (localPtr p b d).toNat+8 ≤ 2^64 :=
  subvalid g.stack (g.localInside (off := d) fit (by decide))

end Quic.StreamOut.Registered

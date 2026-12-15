import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Request
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

theorem removalAddress (e : Loaded l a) (srv : Services a d) :
    d.actualEntry = (buffers a).entry + 784 ∧
    Remove.returnPC d = (buffers a).entry + 80 := by
  have ent : (buffers a).entry = l.actualEntry := by change a.caller.actualEntry = _;rw [e.caller]
  rw [(remove_pos e srv).2.1,(remove_pos e srv).2.2,← ent]
  refine ⟨?_,rfl⟩
  cases os <;> rfl

theorem requestData (e : Loaded l a) {u : Memory}
    (mem : s.mem = request (buffers a) u)
    (req : reg s 1 = nestedOffset (buffers a)) :
    (R.capacity s).toNat = 6 ∧ (R.index s).toNat = 0 := by
  let p := buffers a
  have words := requestWords e.geometry u
  change (s.mem.read64 (reg s 1 + 8)).toNat = 6 ∧ (s.mem.read64 (reg s 1)).toNat = 0
  rw [mem,req,show nestedOffset p + 8 = frame p + BitVec.ofNat 64 40 by unfold nestedOffset;bv_omega,
    words.2,show nestedOffset p = frame p + BitVec.ofNat 64 32 from rfl,words.1]
  exact ⟨rfl,rfl⟩

end Quic.StreamAdvance.ARM64

import Proofs.QuicStreamTellRISCV64Stops
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellSchedule
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {other : Invocation} {y : Segment} {zs : HeapLog}

/-- Only public fields occur in this recursion. The caller instantiates it
    with masked states and payloads, keeping each nested trace concrete. -/
def schedule (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) (q : Request) :
    List Segment → Quic.StreamTell.State → Shape →
      ReceiveLog rest.Log → Quic.StreamTell.State → Shape → Bool → Prop
  | [], state, top, log, out, post, more =>
    log = (headLog a.b).map Observation.step ∧ out = state ∧ post = top ∧ more = true
  | x::xs, state, top, log, out, post, more =>
    if x.offset ≠ state.credit.stream.consumed.toNat then
      log = (inspectLog a.b x).map Observation.step ∧ out = state ∧ post = top ∧ more = true
    else if room q state < 40 then
      (∃ rs, CheckedRoom a .data rs ∧ log = shortLog a inner rest x rs) ∧
        out = state ∧ post = top ∧ more = false
    else if selectedSize q state x < x.data.length then
      (∃ rs ys, CheckedRoom a .data rs ∧ DataSeen a inner state.count (selectedSize q state x) ys ∧
        log = partialLog a inner rest x state.count (room q state) rs ys) ∧
        out = remaining state x xs (selectedSize q state x) ∧ post = top ∧ more = false
    else
      ∃ rs ys zs tail, FullSeen a inner top x.block state.count x.data.length rs ys zs ∧
        log = List.append (fullLog a inner rest x state.count (room q state) rs ys zs) tail ∧
        schedule a inner rest q xs (received state x xs (selectedSize q state x))
          (advance a.b.extent top x.block) tail out post more

theorem shortLogSame (same : a.b = other.b) (blk : x.block = y.block) (rs : RoomLog) :
    shortLog a inner rest x rs = shortLog other inner rest y rs := by
  unfold shortLog inspectLog gapLog blockPtr decisionLog queryLog
  rw [same,blk]
  rfl

theorem partialLogSame (same : a.b = other.b) (links : a.calls = other.calls)
    (blk : x.block = y.block) (len : x.data.length = y.data.length)
    (count r : Nat) (rs : RoomLog) (ys : StreamLog) :
    partialLog a inner rest x count r rs ys = partialLog other inner rest y count r rs ys := by
  unfold partialLog
  have eq := deliveredLogSame (a := a) (other := other) (inner := inner) (rest := heapChildren a rest)
    count r rs ys same links blk len
  rw [eq,same,len,retainLogSame _ blk len]
  rfl

theorem fullLogMask (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (x : Segment) (count r : Nat) (rs : RoomLog) (ys : StreamLog) (zs : HeapLog) :
    fullLog a inner rest x count r rs ys zs = fullLog a inner rest x.mask count r rs ys zs := by
  unfold fullLog
  rw [deliveredLogSame (x := x) (y := x.mask) count r rs ys (rfl : a.b = a.b) rfl rfl (maskedLength x).symm,
    releaseLogSame (x := x) (y := x.mask) zs (rfl : a.b = a.b) rfl]

end Quic.StreamTell.RISCV64

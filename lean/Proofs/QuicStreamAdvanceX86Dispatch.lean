import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Request
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

theorem removalAddress (e : Loaded l a) (srv : Services a d) :
    d.actualEntry = (buffers a).entry + 656 ∧
    Remove.returnPC d = (buffers a).entry + 97 := by
  have ent : (buffers a).entry = l.actualEntry := by change a.caller.actualEntry = _;rw [e.caller]
  rw [(remove_pos e srv).2.1,(remove_pos e srv).2.2,← ent]
  refine ⟨?_,rfl⟩
  cases os <;> rfl

theorem removeCanonical (e : Loaded l a) (srv : Services a d) :
    canonical ((buffers a).entry + 656) = true := by
  have h := remove_contains e srv (i := 0) (by decide)
  rw [show d.actualEntry + BitVec.ofNat 64 0 = d.actualEntry from BitVec.add_zero _,
    (removalAddress e srv).1] at h
  exact (e.removeExecutable _ h).2

def pushed (p : Buffers) (u : Mem) :=
  (request p u).writeSize .q (frame p) (addr p.entry 97)

theorem requestData (e : Loaded l a) {u : Mem} (mem : s.mem = pushed (buffers a) u)
    (req : s.regs.rsi = nestedOffset (buffers a)) (sp : s.regs.rsp = frame (buffers a)) :
    (R.capacity s).toNat = 6 ∧ (R.index s).toNat = 0 ∧
    Quic.RangesRemove.X86_64.returnAddress s = addr (buffers a).entry 97 := by
  let p := buffers a
  have words := requestWords e.geometry u
  have zero : frame p = frame p + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  unfold R.capacity R.index Quic.RangesRemove.X86_64.returnAddress
  rw [mem,req,sp,show nestedOffset p + 8 = frame p + BitVec.ofNat 64 32 by unfold nestedOffset;bv_omega,
    show nestedOffset p = frame p + BitVec.ofNat 64 24 from rfl]
  unfold pushed
  have keep (i : Nat) (fit : i + 8 ≤ 56) (lo : 8 ≤ i) :=
    stack_keep e.geometry (request p u) i 0 fit (by decide) (by omega) (addr p.entry 97)
  have w := stack_written e.geometry (request p u) 0 (by decide) (addr p.entry 97)
  have k24 := keep 24 (by decide) (by decide)
  have k32 := keep 32 (by decide) (by decide)
  rw [← zero] at w k24 k32
  rw [k24,k32,words.1,words.2,w]
  exact ⟨rfl,rfl,rfl⟩

end Quic.StreamAdvance.X86_64

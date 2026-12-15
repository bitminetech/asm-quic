import Proofs.QuicStreamAdvanceRelocation
import Proofs.QuicStreamAdvanceARM64Grants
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
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}


theorem Saved.stateWrite {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {initial : State} {stream : Nat} {m t : Memory} (saved : Saved p initial stream m)
    (writes : MemoryFrame p.stateRegion.Contains m t) : Saved p initial stream t := by
  have same (off : Nat) (fit : off + 8 ≤ 48) :
      t.read64 (frame p + BitVec.ofNat 64 off) = m.read64 (frame p + BitVec.ofNat 64 off) := by
    apply writes.read64
    intro i hi bad
    exact geo.stateApart (p.stackRead os.profile) (by simp) _ bad
      (stack_mem geo fit (by decide) i hi)
  have noOffset : frame p + BitVec.ofNat 64 0 = frame p := by exact BitVec.add_zero _
  have fp := same 0 (by decide)
  rw [noOffset] at fp
  exact ⟨fp.trans saved.fp, (same 8 (by decide)).trans saved.lr,
    (same 16 (by decide)).trans saved.state, (same 24 (by decide)).trans saved.stream⟩

open Quic.RangesRemove.ARM64 (callMemory byte_bridge copyRanges copyRange)

theorem copyPerm (b : Address) (i n : Nat) (m : Memory) :
    MemoryFrame (fun _ => True) m (copyRanges b i m n) := by
  induction n generalizing m i with
  | zero => exact .refl _ _
  | succ n ih =>
    rw [copyRanges]
    apply MemoryFrame.trans _ (ih (i+1) (copyRange m b i))
    unfold copyRange
    exact (MemoryFrame.word _ _ _ (fun _ _ => trivial)).trans
      (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem callPerm (s : State) : MemoryFrame (fun _ => True) s.mem (callMemory s) := by
  unfold callMemory
  dsimp only
  split
  · refine (copyPerm _ _ _ _).trans ⟨fun _ bad => absurd trivial bad,
      fun _ => perm_write8 _ _ _ _, fun _ _ h => Quic.RangesRemove.ARM64.readable_write8 _ _ _ _ _ h⟩
  · exact .refl _ _

theorem removeEffect (e : Loaded l a) {t : State} (mem : t.mem = callMemory s)
    (arg : s.readReg64 (.gpr 0) = listPtr (buffers a) (streamKey a))
    (cap : (R.capacity s).toNat = 6) (idx : (R.index s).toNat = 0) :
    MemoryFrame (buffers a).stateRegion.Contains s.mem t.mem ∧
      stateBytes (bytes t.mem) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes s.mem) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have bound : (s.readReg64 (.gpr 0)).toNat + RangesRemove.listSize (R.capacity s).toNat ≤ 2^64 := by
    rw [cap,arg]; exact list_valid e.geometry (tableFit a)
  have eq := byte_bridge s bound
  rw [cap,idx,arg,← mem] at eq
  have same : bytes t.mem = RangesRemove.byteAfter (bytes s.mem)
      (listPtr (buffers a) (streamKey a)).toNat 0 6 := eq
  refine ⟨?_,removeState e.geometry (tableFit a) same⟩
  have perm := callPerm s
  rw [← mem] at perm
  refine ⟨?_,perm.perm,perm.readable⟩
  intro v out
  have h := removeFrame e.geometry (tableFit a) same v out
  rw [bytes_address,bytes_address] at h
  exact congrArg UInt8.toBitVec h

end Quic.StreamAdvance.ARM64

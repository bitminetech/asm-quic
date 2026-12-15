import Proofs.QuicStreamAdvanceRelocation
import Proofs.QuicStreamAdvanceX86Grants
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
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}


theorem Saved.stateWrite {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {stream : Nat} {m t : Mem} (saved : Saved p stream m)
    (writes : MemoryFrame p.stateRegion.Contains m t) : Saved p stream t := by
  have same (off : Nat) (fit : off + 8 ≤ 56) :
      t.readSize .q (frame p + BitVec.ofNat 64 off) = m.readSize .q (frame p + BitVec.ofNat 64 off) := by
    apply writes.read64
    intro i hi bad
    exact geo.stateApart (p.stackRead os.profile) (by simp) _ bad
      (stack_mem geo fit (by decide) i hi)
  have mid : workingStack p + 8 = frame p + BitVec.ofNat 64 16 := by
    unfold workingStack; rw [BitVec.add_assoc]; rfl
  have ret : p.sp = frame p + BitVec.ofNat 64 48 := by unfold frame; bv_omega
  refine ⟨(same 8 (by decide)).trans saved.state,?_,?_⟩
  · rw [mid,same 16 (by decide),← mid]; exact saved.stream
  · rw [ret,same 48 (by decide),← ret]; exact saved.returning

open Quic.RangesRemove.X86_64 (callMemory byte_bridge)

theorem removeEffect (e : Loaded l a) {t : Cpu} (mem : t.mem = callMemory s)
    (arg : s.regs.rdi = listPtr (buffers a) (streamKey a))
    (cap : (R.capacity s).toNat = 6) (idx : (R.index s).toNat = 0) :
    MemoryFrame (buffers a).stateRegion.Contains s.mem t.mem ∧
      stateBytes (bytes t.mem) (buffers a) = RangesRemove.byteAfter
        (stateBytes (bytes s.mem) (buffers a)) (ranges (streamKey a)) 0 6 := by
  have bound : (s.regs.rdi).toNat + RangesRemove.listSize (R.capacity s).toNat ≤ 2^64 := by
    rw [cap,arg]; exact list_valid e.geometry (tableFit a)
  have eq := byte_bridge s bound
  rw [cap,idx,arg,← mem] at eq
  have same : bytes t.mem = RangesRemove.byteAfter (bytes s.mem)
      (listPtr (buffers a) (streamKey a)).toNat 0 6 := eq
  refine ⟨?_,removeState e.geometry (tableFit a) same⟩
  intro v out
  have h := removeFrame e.geometry (tableFit a) same v out
  rw [bytes_address,bytes_address] at h
  exact congrArg UInt8.toBitVec h

end Quic.StreamAdvance.X86_64

import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Site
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


theorem countRead (e : Loaded l a) (view : View (buffers a) (arena a s) m) :
    (s.mem.read (listPtr (buffers a) (streamKey a))).toNat =
      RangesRemove.count m (ranges (streamKey a)) := by
  rw [← view.count (tableFit a)]
  unfold RangesRemove.count arena stateBytes
  rw [← list_nat e.geometry (tableFit a)]
  rw [bytes_address]
  rfl

open Quic.HeapFree.X86_64 (cmp)

theorem countFlag (s : Cpu) (v : Address) :
    (cmp s .b (s.mem.readSize .b v) 0).flags.zf = decide ((s.mem.read v).toNat = 0) := by
  simp [cmp,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,Size.mask,
    Mem.readSize,Mem.readN,Size.bytes]
  <;> apply Bool.eq_iff_iff.mpr
  <;> simp only [beq_iff_eq,decide_eq_true_eq,BitVec.and_assoc,BitVec.and_self]
  rw [BitVec.toNat_eq,BitVec.toNat_and,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change ((s.mem.read v).toNat &&& (2^8-1) = 0) ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (s.mem.read v).isLt]


end Quic.StreamAdvance.X86_64

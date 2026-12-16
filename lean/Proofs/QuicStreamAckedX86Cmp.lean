import Proofs.QuicHeapFreeX86Words
import Proofs.QuicStreamAckedX86Inserted
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.HeapFree.X86_64 (comparison_carry comparison_zero cmp atPC write)

theorem above_flag (s : Cpu) (x y : Address) :
    (!(cmp s .q x y).flags.cf && !(cmp s .q x y).flags.zf) = decide (y < x) := by
  rw [comparison_carry,comparison_zero]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem select_effect (base : Address) (s : Cpu)
    (h : (!s.flags.cf && !s.flags.zf) = decide (s.regs.rax < s.regs.r13)) :
    scalar base s 116 = atPC base 120 (write s .rax
      (if s.regs.rax ≤ s.regs.r13 then s.regs.r13 else s.regs.rax)) := by
  simp only [scalar,h,decide_eq_true_eq]
  split <;> split
  · rfl
  · bv_omega
  · have eq : s.regs.rax = s.regs.r13 := by bv_omega
    rw [← eq]; cases s; rfl
  · cases s; rfl

end Quic.StreamAcked.X86_64

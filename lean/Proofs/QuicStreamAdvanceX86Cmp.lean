import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86TestCount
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

open Quic.HeapFree.X86_64 (comparison_carry cmp atPC write)

theorem select_effect (base : Address) (s : Cpu)
    (flag : s.flags.cf = decide (s.regs.rax.toNat < s.regs.rdx.toNat)) :
    scalar base s 56 = atPC base 60 (write s .rax
      (if s.regs.rax ≤ s.regs.rdx then s.regs.rdx else s.regs.rax)) := by
  simp only [scalar,flag,decide_eq_true_eq]
  split <;> split
  · rfl
  · bv_omega
  · have eq : s.regs.rdx = s.regs.rax := by bv_omega
    rw [eq]; rfl
  · rfl

end Quic.StreamAdvance.X86_64

import Proofs.QuicHandshakeCompleteRISCV64ChildFrame
import Proofs.QuicHandshakeCompleteRISCV64DiscardRun

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

variable {i : ActualInput a d s}

theorem DiscardArgs.resume (h : DiscardArgs a s) (e : Loaded l a)
    (r : DiscardSpace.Machine.RISCV64.Returned (discardCall a d s i) t) :
    Control a t ∧ AtSite a t (resumeOffset .discard) := by
  have layout : DiscardSpace.Machine.RISCV64.buffers (discardCall a d s i) = discardBuffers (buffers a) d :=
    h.layout e d
  have mem := r.writes
  rw [layout] at mem
  have child : MemoryFrame (childWrite .linuxRV (buffers a)) (bytes a s) (bytes a t) :=
    fun v out => mem v fun hit => out (discard_child e.geometry d hit)
  have spills := h.saved.child e.geometry child
  have writes := h.writes.trans (child.weaken fun _ => child_mutable)
  have pc := r.pc
  rw [layout] at pc
  have back : AtSite a t (resumeOffset .discard) := by
    change t.regs.get? .PC = some (continuation (d.load .discard)) at pc
    rw [continuation_eq (bound_calls e d)] at pc
    exact pc
  have kept (j : Register) (no : ¬ DiscardSpace.Machine.RISCV64.scratchReg j) :
      s.regs.get? j = t.regs.get? j := r.regs j no
  have fr : CallFrame a t := by
    refine ⟨?_,fun j hj => (h.fixed.1.ram j hj).trans (r.footprint j hj),
      h.fixed.1.retains.trans r.retains⟩
    intro j nj
    apply (h.fixed.1.regs j nj).trans
    apply kept
    intro yes
    apply nj
    simp only [DiscardSpace.Machine.RISCV64.scratchReg,volatileReg,List.mem_cons,List.not_mem_nil,or_false] at yes ⊢
    rcases yes with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  refine ⟨⟨?_,⟨fr,?_,?_,?_⟩,spills,writes⟩,back⟩
  · exact (kept .x2 (by simp [DiscardSpace.Machine.RISCV64.scratchReg])).symm.trans (show s.regs.get? .x2 = some _ from word_seen h.sp (by decide))
  · exact (kept .x25 (by simp [DiscardSpace.Machine.RISCV64.scratchReg])).symm.trans (show s.regs.get? .x25 = some _ from word_seen h.fixed.2.1 (by decide))
  · exact (kept .x26 (by simp [DiscardSpace.Machine.RISCV64.scratchReg])).symm.trans (show s.regs.get? .x26 = some _ from word_seen h.fixed.2.2.1 (by decide))
  · exact (kept .x27 (by simp [DiscardSpace.Machine.RISCV64.scratchReg])).symm.trans (show s.regs.get? .x27 = some _ from word_seen h.fixed.2.2.2 (by decide))

end Quic.HandshakeComplete.Machine.RISCV64

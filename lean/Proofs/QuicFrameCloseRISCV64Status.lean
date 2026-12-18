import Proofs.QuicFrameCloseRISCV64DecoderRun

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


set_option linter.unusedSimpArgs false

def checkStatusLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, []⟩]

theorem checkStatus (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 40))
    {val : Address} (seen : HasWord s 10 (val)) :
    ∃ t, Runs a (checkStatusLog (buffers a)) s t ∧ Control a (original a) t ∧ bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if val ≠ 0 then 90 else 42)) ∧
      HasWord t 10 (val) := by
  have p19 := c.atPC e (off := 40) pc
  have br := one_branch e p19 (by decide) (lhs := 10) (rhs := 0) (target := 90)
    .ne 50 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) seen rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : val ≠ 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 40 s (address load.actualEntry 90)
    have atV : At (a := a) load v 90 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps c.sp (by decide) (by decide),
      jump_keeps c.state (by decide) (by decide),
      jump_keeps c.now (by decide) (by decide),
      jump_keeps c.request (by decide) (by decide)⟩,rfl,?_,
      jump_keeps seen (by decide) (by decide)⟩
    · have run := t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,decide_true] at run
      unfold checkStatusLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 40 s
    have atV : At (a := a) load v 42 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps c.sp (by decide) (by decide),
      skip_keeps c.state (by decide) (by decide),
      skip_keeps c.now (by decide) (by decide),
      skip_keeps c.request (by decide) (by decide)⟩,rfl,?_,
      skip_keeps seen (by decide) (by decide)⟩
    · have run := t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,decide_true] at run
      unfold checkStatusLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.FrameClose.RISCV64

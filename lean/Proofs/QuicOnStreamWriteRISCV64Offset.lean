import Proofs.QuicOnStreamWriteRISCV64Flag

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def offsetLog (p : Buffers) : List Event :=
  [⟨p.entry + 38, 2, [(.read,frameBase p + 80,8)]⟩,
   ⟨p.entry + 40, 4, []⟩]

theorem offset_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 38))
    (result : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) :
    ∃ t, Runs a (offsetLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if a.x.offset = 0 then 216 else 42)) ∧
      HasWord t 10 (a.x.offset) := by
  have cell := locator_cell e
  rw [locator_addr a.b] at result
  have p17 := c.atPC e (off := 38) pc
  have r17 := one_load8 e p17 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 80 rfl (frameBase a.b + 80) rfl
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inr cell.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r17
  rw [mappedWord (a := a) (s := s) cell.fit rfl,result] at r17
  let u18 := regStep load.actualEntry 38 s 10 a.x.offset
  have p18 : At (a := a) load u18 40 := r17.2
  have value : HasWord u18 10 a.x.offset := word_set (validReg _ (by decide)) _
  have br := one_branch e p18 (by decide) (lhs := 10) (rhs := 0) (target := 216)
    .eq 176 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : a.x.offset = 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 40 u18 (address load.actualEntry 216)
    have atV : At (a := a) load v 216 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,jump_keeps value (by decide) (by decide)⟩
    · have run := r17.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      rw [offsetLog,e.entry]
      exact run
    · simp only [h,if_pos,if_neg,if_true,if_false,e.entry]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 40 u18
    have atV : At (a := a) load v 42 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,skip_keeps value (by decide) (by decide)⟩
    · have run := r17.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      rw [offsetLog,e.entry]
      exact run
    · simp only [h,if_pos,if_neg,if_true,if_false,e.entry]
      exact atV.pc

end Quic.OnStreamWrite.RISCV64

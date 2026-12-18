import Proofs.QuicOnStreamWriteRISCV64Allocated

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

def replyLog (p : Buffers) : List Event :=
  [⟨p.entry + 124, 4, [(.read,frameBase p + 104,8)]⟩,
   ⟨p.entry + 126, 2, []⟩]

theorem reply_test {off : BitVec 64} (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (active : Active a s) (pc : s.regs.get? .PC = some (address (buffers a).entry 124))
    (result : wordAt (bytes a s) (a.b.output .linuxRV) = off) :
    ∃ t, Runs a (replyLog a.b) s t ∧ Control a (allocatedArena a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if off = 0 then 202 else 128)) ∧
      HasWord t 10 (off) ∧ Active a t := by
  have cell := output_cell e
  rw [output_addr a.b] at cell
  rw [output_addr a.b] at result
  have p43 := c.atPC e (off := 124) pc
  have r43 := one_load8 e p43 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 104 rfl (frameBase a.b + 104) rfl
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inr cell.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r43
  rw [mappedWord (a := a) (s := s) cell.fit rfl,result] at r43
  let u44 := regStep load.actualEntry 124 s 10 off
  have p44 : At (a := a) load u44 126 := r43.2
  have value : HasWord u44 10 off := word_set (validReg _ (by decide)) _
  have br := one_branch e p44 (by decide) (lhs := 10) (rhs := 0) (target := 202)
    .eq 76 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : off = 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 126 u44 (address load.actualEntry 202)
    have atV : At (a := a) load v 202 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,jump_keeps value (by decide) (by decide),
      ⟨jump_keeps (active.ptr.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (active.count.regKeep (by decide)) (by decide) (by decide)⟩⟩
    · have run := r43.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      rw [replyLog,e.entry]
      exact run
    · simp only [h,if_pos,if_neg,if_true,if_false,e.entry]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 126 u44
    have atV : At (a := a) load v 128 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,skip_keeps value (by decide) (by decide),
      ⟨skip_keeps (active.ptr.regKeep (by decide)) (by decide) (by decide),
        skip_keeps (active.count.regKeep (by decide)) (by decide) (by decide)⟩⟩
    · have run := r43.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      rw [replyLog,e.entry]
      exact run
    · simp only [h,if_pos,if_neg,if_true,if_false,e.entry]
      exact atV.pc

theorem reply_scope (e : Loaded load a) : Scoped .linuxRV a.b (replyLog a.b) := by
  have cell := output_cell e
  rw [output_addr a.b] at cell
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnStreamWrite.RISCV64

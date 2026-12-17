import Proofs.QuicOnOpenStreamRISCV64Flag

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def offsetLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, [(.read,frameBase p + 80,8)]⟩,
   ⟨p.entry + 42, 2, []⟩]

theorem offset_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 40))
    (result : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset) :
    ∃ t, Runs a (offsetLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if a.x.offset = 0 then 92 else 44)) ∧
      HasWord t 10 (a.x.offset) := by
  have cell := request_cell e
  rw [request_addr a.b] at result
  have p18 := c.atPC e (off := 40) pc
  have r18 := one_load8 e p18 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 80 rfl (frameBase a.b + 80) rfl
    ⟨.inr rfl,cell.aligned,.inr (.inr (.inr cell.read))⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r18
  rw [mappedWord (a := a) (s := s) cell.fit rfl,result] at r18
  let u19 := regStep load.actualEntry 40 s 10 a.x.offset
  have p19 : At (a := a) load u19 42 := r18.2
  have value : HasWord u19 10 a.x.offset := word_set (validReg _ (by decide)) _
  have br := one_branch e p19 (by decide) (lhs := 10) (rhs := 0) (target := 92)
    .eq 50 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : a.x.offset = 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 42 u19 (address load.actualEntry 92)
    have atV : At (a := a) load v 92 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.actions.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,jump_keeps value (by decide) (by decide)⟩
    · have run := r18.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      rw [offsetLog,e.entry]
      exact run
    · simp only [h,if_pos,if_neg,if_true,if_false,e.entry]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 42 u19
    have atV : At (a := a) load v 44 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.actions.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,skip_keeps value (by decide) (by decide)⟩
    · have run := r18.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      rw [offsetLog,e.entry]
      exact run
    · simp only [h,if_pos,if_neg,if_true,if_false,e.entry]
      exact atV.pc

end Quic.OnOpenStream.RISCV64

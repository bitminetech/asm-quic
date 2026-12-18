import Proofs.QuicOnStreamWriteRISCV64Logic
import Proofs.QuicOnStreamWriteSelection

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
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def flagLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 42, 4, []⟩,
   ⟨p.entry + 46, 4, [(.read,flagAt p x,8)]⟩,
   ⟨p.entry + 50, 2, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 60, 4, []⟩]

theorem flag_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 42)) (nz : a.x.offset ≠ 0)
    {flag : Address} (correct : flag = a.x.flags)
    (result : HasWord s 10 (a.x.offset)) :
    ∃ t, Runs a (flagLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if flag &&& 2064 ≠ 0 then 216 else 64)) ∧
      HasWord t 18 (streamPtr a.b a.x) := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.flag e.geometry nz
  rw [← correct] at read
  have fit := subvalid e.geometry.state hit
  have p19 := c.atPC e (off := 42) pc
  have r19 := one_add e p19 (by decide) (lhs := 9) (rhs := 10) (dst := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c.state result rfl
  let u20 := regStep load.actualEntry 42 s 18 (streamPtr a.b a.x)
  have p20 : At (a := a) load u20 46 := r19.2
  have v20 : HasWord u20 18 (streamPtr a.b a.x) := word_set (validReg _ (by decide)) _
  have r20 := one_load8 e p20 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v20 48 rfl (flagAt a.b a.x) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r20
  rw [mappedWord (a := a) (s := u20) fit (show bytes a u20 = bytes a s from rfl),read] at r20
  let u21 := regStep load.actualEntry 46 u20 5 (flag)
  have p21 : At (a := a) load u21 50 := r20.2
  have v21 : HasWord u21 5 (flag) := word_set (validReg _ (by decide)) _
  have r21 := load_mask_hi e p21
  let u22 := regStep load.actualEntry 50 u21 31 (4096)
  have p22 : At (a := a) load u22 52 := r21.2
  have v22 : HasWord u22 31 (4096) := word_set (validReg _ (by decide)) _
  have r22 := one_addi e p22 (by decide) (src := 31) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v22 (-2032) rfl
  let u23 := regStep load.actualEntry 52 u22 31 (2064)
  have p23 : At (a := a) load u23 56 := r22.2
  have v23 : HasWord u23 31 (2064) := word_set (validReg _ (by decide)) _
  have r23 := one_and e p23 (by decide) (lhs := 5) (rhs := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((v21.regKeep (by decide)).regKeep (by decide)) v23 rfl
  let u24 := regStep load.actualEntry 56 u23 5 (flag &&& 2064)
  have p24 : At (a := a) load u24 60 := r23.2
  have v24 : HasWord u24 5 (flag &&& 2064) := word_set (validReg _ (by decide)) _
  have br := one_branch e p24 (by decide) (lhs := 5) (rhs := 0) (target := 216)
    .ne 156 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v24 rfl rfl (pc_relative _ _ rfl) (by decide)
  have loc : reg u20 .x18 + 48 = flagAt a.b a.x := by
    change u20.regs.get? .x18 = some (streamPtr a.b a.x) at v20
    simp [reg,v20,flagAt]
  unfold flagLog
  by_cases h : flag &&& 2064 ≠ 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 60 u24 (address load.actualEntry 216)
    have atV : At (a := a) load v 216 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      jump_keeps ((((v20.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((((r19.1.append r20.1).append r21.1).append r22.1).append r23.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,loc] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 60 u24
    have atV : At (a := a) load v 64 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      skip_keeps ((((v20.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((((r19.1.append r20.1).append r21.1).append r22.1).append r23.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,loc] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.OnStreamWrite.RISCV64

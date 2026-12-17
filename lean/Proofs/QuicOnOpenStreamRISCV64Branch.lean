import Proofs.QuicOnOpenStreamRISCV64Offset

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

def flagLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, [(.read,flagAt p x,8)]⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 54, 4, []⟩]

theorem flag_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 44)) (nz : a.x.offset ≠ 0)
    {flag : Address} (correct : flag = stateFlag a.x)
    (result : HasWord s 10 (a.x.offset)) :
    ∃ t, Runs a (flagLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if flag ≠ 2 then 92 else 58)) ∧
      HasWord t 9 (a.b.state + a.x.offset) := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.flag e.geometry nz
  rw [← correct] at read
  have fit := subvalid e.geometry.state hit
  have p20 := c.atPC e (off := 44) pc
  have r20 := one_add e p20 (by decide) (lhs := 18) (rhs := 10) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) _ _ c.state result rfl
  let u21 := regStep load.actualEntry 44 s 9 (a.b.state+a.x.offset)
  have p21 : At (a := a) load u21 48 := r20.2
  have loc : HasWord u21 9 (a.b.state+a.x.offset) := word_set (validReg _ (by decide)) _
  have r21 := one_load8 e p21 (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ loc 8 rfl (flagAt a.b a.x) rfl
    ⟨.inr rfl,align,.inr (.inl hit)⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r21
  rw [mappedWord (a := a) (s := u21) fit (show bytes a u21 = bytes a s from rfl),read] at r21
  let u22 := regStep load.actualEntry 48 u21 5 (flag)
  have p22 : At (a := a) load u22 52 := r21.2
  have value : HasWord u22 5 (flag) := word_set (validReg _ (by decide)) _
  have r22 := one_addi e p22 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u23 := regStep load.actualEntry 52 u22 6 2
  have p23 : At (a := a) load u23 54 := r22.2
  have lhs : HasWord u23 5 (flag) := value.regKeep (by decide)
  have rhs : HasWord u23 6 2 := word_set (validReg _ (by decide)) _
  have br := one_branch e p23 (by decide) (lhs := 5) (rhs := 6) (target := 92)
    .ne 38 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : flag ≠ 2
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 54 u23 (address load.actualEntry 92)
    have atV : At (a := a) load v 92 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((c.actions.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      jump_keeps ((loc.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((r20.1.append r21.1).append r22.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg9 loc] at run
      rw [flagLog,e.entry]
      exact run
    · simp only [if_pos h,e.entry]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 54 u23
    have atV : At (a := a) load v 58 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((c.actions.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      skip_keeps ((loc.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((r20.1.append r21.1).append r22.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg9 loc] at run
      rw [flagLog,e.entry]
      exact run
    · simp only [if_neg h,e.entry]
      exact atV.pc

end Quic.OnOpenStream.RISCV64

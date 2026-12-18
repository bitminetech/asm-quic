import Proofs.QuicOnStreamWriteRISCV64Compare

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

def spanLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 72, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 78, 4, []⟩,
   ⟨p.entry + 82, 4, []⟩,
   ⟨p.entry + 86, 4, []⟩]

theorem span_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 72)) (nz : a.x.offset ≠ 0) (live : Live a s) :
    ∃ t, Runs a (spanLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if spanFull a.x then 202 else 90)) ∧
      Live a t ∧ HasWord t 5 (BitVec.ofNat 64 a.x.written) := by
  obtain ⟨hit,align,read⟩ := (c.view.transfer e.geometry e.input).written e.geometry nz
  have fit := subvalid e.geometry.state hit
  have p27 := c.atPC e (off := 72) pc
  have r27 := one_load8 e p27 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ live.ptr 96 rfl (streamPtr a.b a.x + 96) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r27
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r27
  let u28 := regStep load.actualEntry 72 s 5 (BitVec.ofNat 64 a.x.written)
  have p28 : At (a := a) load u28 76 := r27.2
  have v28 : HasWord u28 5 (BitVec.ofNat 64 a.x.written) := word_set (validReg _ (by decide)) _
  have r28 := one_addi e p28 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u29 := regStep load.actualEntry 76 u28 6 (-1)
  have p29 : At (a := a) load u29 78 := r28.2
  have v29 : HasWord u29 6 (-1) := word_set (validReg _ (by decide)) _
  have r29 := one_srli e p29 (by decide) (src := 6) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v29 2 rfl
  let u30 := regStep load.actualEntry 78 u29 6 (0x3fffffffffffffff#64)
  have p30 : At (a := a) load u30 82 := r29.2
  have v30 : HasWord u30 6 (0x3fffffffffffffff#64) := word_set (validReg _ (by decide)) _
  have r30 := one_sub e p30 (by decide) (lhs := 6) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v30 ((v28.regKeep (by decide)).regKeep (by decide)) rfl
  let u31 := regStep load.actualEntry 82 u30 6 (0x3fffffffffffffff#64 - BitVec.ofNat 64 a.x.written)
  have p31 : At (a := a) load u31 86 := r30.2
  have v31 : HasWord u31 6 (0x3fffffffffffffff#64 - BitVec.ofNat 64 a.x.written) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p31 (by decide) (lhs := 6) (rhs := 22) (target := 202)
    116 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) v31 ((((live.count.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  have loc : reg s .x18 = streamPtr a.b a.x := by
    have ptr : s.regs.get? .x18 = some (streamPtr a.b a.x) := live.ptr
    simp [reg,ptr]
  unfold spanFull spanLog
  by_cases h : (0x3fffffffffffffff#64 - BitVec.ofNat 64 a.x.written).toNat < (BitVec.ofNat 64 a.x.count).toNat
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 86 u31 (address load.actualEntry 202)
    have atV : At (a := a) load v 202 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      ⟨jump_keeps ((((live.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((((live.count.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,jump_keeps (((v28.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := (((r27.1.append r28.1).append r29.1).append r30.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,loc] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 86 u31
    have atV : At (a := a) load v 90 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      ⟨skip_keeps ((((live.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((((live.count.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,skip_keeps (((v28.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := (((r27.1.append r28.1).append r29.1).append r30.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,loc] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.OnStreamWrite.RISCV64

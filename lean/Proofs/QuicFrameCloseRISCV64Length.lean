import Proofs.QuicFrameCloseRISCV64Compare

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


open Quic.HeapAlloc.Registered (inside_offset offset_nat)
set_option linter.unusedSimpArgs false

theorem slot0 (p : Buffers) :
    (p.args .linuxRV).slot 0 = frameBase p + 112 := by
  change p.output .linuxRV + BitVec.ofNat 64 (8 * 0) = _
  unfold Buffers.output
  rw [← frame_eq p,BitVec.add_assoc]
  rfl

theorem slot1 (p : Buffers) :
    (p.args .linuxRV).slot 1 = frameBase p + 120 := by
  change p.output .linuxRV + BitVec.ofNat 64 (8 * 1) = _
  unfold Buffers.output
  rw [← frame_eq p,BitVec.add_assoc]
  rfl

theorem slot2 (p : Buffers) :
    (p.args .linuxRV).slot 2 = frameBase p + 128 := by
  change p.output .linuxRV + BitVec.ofNat 64 (8 * 2) = _
  unfold Buffers.output
  rw [← frame_eq p,BitVec.add_assoc]
  rfl

theorem slot3 (p : Buffers) :
    (p.args .linuxRV).slot 3 = frameBase p + 136 := by
  change p.output .linuxRV + BitVec.ofNat 64 (8 * 3) = _
  unfold Buffers.output
  rw [← frame_eq p,BitVec.add_assoc]
  rfl

def checkLengthLog (p : Buffers) : List Event :=
  [⟨p.entry + 42, 4, [(.read,p.request + 8,8)]⟩,
   ⟨p.entry + 46, 2, [(.read,frameBase p + 136,8)]⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, [(.read,frameBase p + 128,8)]⟩,
   ⟨p.entry + 54, 4, []⟩]

theorem checkLength (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 42))
    {afterLen count : Address}
    (endPos : wordAt (bytes a s) ((a.b.args .linuxRV).slot 3) = afterLen)
    (reason : wordAt (bytes a s) ((a.b.args .linuxRV).slot 2) = count) :
    ∃ t, Runs a (checkLengthLog (buffers a)) s t ∧ Control a (original a) t ∧ bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat then 88 else 58)) := by
  have g := e.geometry
  have hit : inside a.b.input (a.b.request+8) 8 :=
    inside_offset g.event (d := 8) (by change 8 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have stop := (decoderWords g c.view e.input).2
  have pos := resultWord g (j := 3) (by decide)
  have len := resultWord g (j := 2) (by decide)
  rw [slot3 a.b] at pos endPos
  rw [slot2 a.b] at len reason
  have align : (a.b.request+8).toNat % 8 = 0 := by
    have off := offset_nat g.event (d := 8) (w := 8) (by change 8+8 ≤ 24; decide) (by decide)
    simp only [Buffers.input] at off
    change (a.b.request + BitVec.ofNat 64 8).toNat % 8 = 0
    rw [off]
    have := g.requestAlign
    omega
  have p20 := c.atPC e (off := 42) pc
  have r20 := one_load8 e p20 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.request 8 rfl (a.b.request+8) rfl
    ⟨.inr (.inr rfl),align,(.inl hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r20
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),stop] at r20
  let u21 := regStep load.actualEntry 42 s 5 (BitVec.ofNat 64 a.b.stop)
  have p21 : At (a := a) load u21 46 := r20.2
  have v21 : HasWord u21 5 (BitVec.ofNat 64 a.b.stop) := word_set (validReg _ (by decide)) _
  have r21 := one_load8 e p21 (by decide) (src := 2) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (c.sp.regKeep (by decide)) 136 rfl (frameBase a.b+136) rfl
    ⟨.inr (.inr rfl),pos.aligned,(.inr (.inr pos.read))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r21
  rw [mappedWord (a := a) (s := u21) pos.fit (show bytes a u21 = bytes a s from rfl),endPos] at r21
  let u22 := regStep load.actualEntry 46 u21 6 (afterLen)
  have p22 : At (a := a) load u22 48 := r21.2
  have v22 : HasWord u22 6 (afterLen) := word_set (validReg _ (by decide)) _
  have r22 := one_sub e p22 (by decide) (lhs := 5) (rhs := 6) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (v21.regKeep (by decide)) v22 rfl
  let u23 := regStep load.actualEntry 48 u22 5 (BitVec.ofNat 64 a.b.stop - afterLen)
  have p23 : At (a := a) load u23 52 := r22.2
  have v23 : HasWord u23 5 (BitVec.ofNat 64 a.b.stop - afterLen) := word_set (validReg _ (by decide)) _
  have r23 := one_load8 e p23 (by decide) (src := 2) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 128 rfl (frameBase a.b+128) rfl
    ⟨.inr (.inr rfl),len.aligned,(.inr (.inr len.read))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r23
  rw [mappedWord (a := a) (s := u23) len.fit (show bytes a u23 = bytes a s from rfl),reason] at r23
  let u24 := regStep load.actualEntry 52 u23 6 (count)
  have p24 : At (a := a) load u24 54 := r23.2
  have v24 : HasWord u24 6 (count) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p24 (by decide) (lhs := 5) (rhs := 6) (target := 88)
    34 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (v23.regKeep (by decide)) v24 rfl (pc_relative _ _ rfl) (by decide)
  have req : reg s .x19 = a.b.request := by
    have r : s.regs.get? .x19 = some a.b.request := c.request
    simp [reg,r]
  have sp1 : reg u21 .x2 = frameBase a.b := reg2 (c.sp.regKeep (by decide))
  have sp3 : reg u23 .x2 = frameBase a.b := reg2 (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  by_cases h : (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 54 u24 (address load.actualEntry 88)
    have atV : At (a := a) load v 88 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.now.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_⟩
    · have run := (((r20.1.append r21.1).append r22.1).append r23.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,req,sp1,sp3] at run
      unfold checkLengthLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 54 u24
    have atV : At (a := a) load v 58 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.now.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_⟩
    · have run := (((r20.1.append r21.1).append r22.1).append r23.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,req,sp1,sp3] at run
      unfold checkLengthLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.FrameClose.RISCV64

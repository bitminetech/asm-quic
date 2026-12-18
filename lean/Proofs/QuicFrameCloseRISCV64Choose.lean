import Proofs.QuicFrameCloseRISCV64Mark
import Proofs.QuicFrameCloseKind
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

def chooseLog (p : Buffers) : List Event :=
  [⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 66, 2, []⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 70, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 74, 2, []⟩,
   ⟨p.entry + 76, 4, []⟩]

theorem choose (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 64)) :
    ∃ t, Runs a (chooseLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧ bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if (if a.b.app then 29 else 28 : Address) = 28 then 82 else 80)) ∧
      HasWord t 10 (a.b.state) ∧
      HasWord t 11 (a.b.now) ∧
      HasWord t 12 (frameBase a.b + 112) := by
  have g := e.geometry
  have hit : inside a.b.input (a.b.request+16) 8 :=
    inside_offset g.event (d := 16) (by change 16 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have read := markedKind g c.view e.input
  have align : (a.b.request+16).toNat % 8 = 0 := by
    have off := offset_nat g.event (d := 16) (w := 8) (by change 16+8 ≤ 24; decide) (by decide)
    simp only [Buffers.input] at off
    change (a.b.request + BitVec.ofNat 64 16).toNat % 8 = 0
    rw [off]
    have := g.requestAlign
    omega
  have p27 := c.atPC e (off := 64) pc
  have r27 := one_add e p27 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl c.state rfl
  dsimp only at r27
  rw [BitVec.zero_add] at r27
  let u28 := regStep load.actualEntry 64 s 10 (a.b.state)
  have p28 : At (a := a) load u28 66 := r27.2
  have v28 : HasWord u28 10 (a.b.state) := word_set (validReg _ (by decide)) _
  have r28 := one_add e p28 (by decide) (lhs := 0) (rhs := 18) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (c.now.regKeep (by decide)) rfl
  dsimp only at r28
  rw [BitVec.zero_add] at r28
  let u29 := regStep load.actualEntry 66 u28 11 (a.b.now)
  have p29 : At (a := a) load u29 68 := r28.2
  have v29 : HasWord u29 11 (a.b.now) := word_set (validReg _ (by decide)) _
  have r29 := one_addi e p29 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((c.sp.regKeep (by decide)).regKeep (by decide)) 112 rfl
  let u30 := regStep load.actualEntry 68 u29 12 (frameBase a.b + 112)
  have p30 : At (a := a) load u30 70 := r29.2
  have v30 : HasWord u30 12 (frameBase a.b + 112) := word_set (validReg _ (by decide)) _
  have r30 := one_load8 e p30 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 16 rfl (a.b.request+16) rfl
    ⟨.inr (.inr rfl),align,(.inl hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r30
  rw [mappedWord (a := a) (s := u30) fit (show bytes a u30 = bytes a s from rfl),read] at r30
  let u31 := regStep load.actualEntry 70 u30 5 ((if a.b.app then 29 else 28 : Address))
  have p31 : At (a := a) load u31 74 := r30.2
  have v31 : HasWord u31 5 ((if a.b.app then 29 else 28 : Address)) := word_set (validReg _ (by decide)) _
  have r31 := one_addi e p31 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 28 rfl
  let u32 := regStep load.actualEntry 74 u31 6 (28)
  have p32 : At (a := a) load u32 76 := r31.2
  have v32 : HasWord u32 6 (28) := word_set (validReg _ (by decide)) _
  have br := one_branch e p32 (by decide) (lhs := 5) (rhs := 6) (target := 82)
    .eq 6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (v31.regKeep (by decide)) v32 rfl (pc_relative _ _ rfl) (by decide)
  have req : reg u30 .x19 = a.b.request := by
    have r : u30.regs.get? .x19 = some a.b.request := (((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    simp [reg,r]
  by_cases h : (if a.b.app then 29 else 28 : Address) = 28
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 76 u32 (address load.actualEntry 82)
    have atV : At (a := a) load v 82 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((((c.now.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      jump_keeps ((((v28.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (((v29.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((v30.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((((r27.1.append r28.1).append r29.1).append r30.1).append r31.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,req] at run
      unfold chooseLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 76 u32
    have atV : At (a := a) load v 80 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((((c.now.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      skip_keeps ((((v28.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (((v29.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((v30.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((((r27.1.append r28.1).append r29.1).append r30.1).append r31.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,req] at run
      unfold chooseLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.FrameClose.RISCV64

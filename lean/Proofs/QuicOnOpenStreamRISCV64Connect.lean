import Proofs.QuicOnOpenStreamRISCV64Push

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

structure Control (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))
  state : HasWord s 18 (buffers a).state
  actions : HasWord s 19 (buffers a).actions
  event : HasWord s 21 (buffers a).event

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 22, 2, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 26, 2, []⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 34, 2, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 10 22) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 36) ∧
      HasWord t 10 ((buffers a).state) ∧ HasWord t 11 ((buffers a).event + 16) ∧
      HasWord t 12 (frameBase (buffers a) + 80) := by
  obtain ⟨view,spill⟩ := c.saving.done
  have p11 : At (a := a) load s 22 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have a10 : HasWord s 10 (buffers a).event := by
    change s.regs.get? .x10 = some (buffers a).event
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.event
  have a11 : HasWord s 11 (buffers a).state := by
    change s.regs.get? .x11 = some (buffers a).state
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.state
  have a12 : HasWord s 12 (buffers a).actions := by
    change s.regs.get? .x12 = some (buffers a).actions
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.actions
  have r11 := one_add e p11 (by decide) (lhs := 0) (rhs := 10) (dst := 21)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl a10 rfl
  dsimp only at r11
  rw [BitVec.zero_add] at r11
  let u12 := regStep load.actualEntry 22 s 21 ((buffers a).event)
  have p12 : At (a := a) load u12 24 := r11.2
  have v12 : HasWord u12 21 ((buffers a).event) := word_set (validReg _ (by decide)) _
  have r12 := one_add e p12 (by decide) (lhs := 0) (rhs := 11) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl (a11.regKeep (by decide)) rfl
  dsimp only at r12
  rw [BitVec.zero_add] at r12
  let u13 := regStep load.actualEntry 24 u12 18 ((buffers a).state)
  have p13 : At (a := a) load u13 26 := r12.2
  have v13 : HasWord u13 18 ((buffers a).state) := word_set (validReg _ (by decide)) _
  have r13 := one_add e p13 (by decide) (lhs := 0) (rhs := 12) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl ((a12.regKeep (by decide)).regKeep (by decide)) rfl
  dsimp only at r13
  rw [BitVec.zero_add] at r13
  let u14 := regStep load.actualEntry 26 u13 19 ((buffers a).actions)
  have p14 : At (a := a) load u14 28 := r13.2
  have v14 : HasWord u14 19 ((buffers a).actions) := word_set (validReg _ (by decide)) _
  have r14 := one_addi e p14 (by decide) (src := 10) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister])
    _ (((a10.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 16 rfl
  let u15 := regStep load.actualEntry 28 u14 11 ((buffers a).event + 16)
  have p15 : At (a := a) load u15 32 := r14.2
  have v15 : HasWord u15 11 ((buffers a).event + 16) := word_set (validReg _ (by decide)) _
  have r15 := one_add e p15 (by decide) (lhs := 0) (rhs := 18) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl ((v13.regKeep (by decide)).regKeep (by decide)) rfl
  dsimp only at r15
  rw [BitVec.zero_add] at r15
  let u16 := regStep load.actualEntry 32 u15 10 ((buffers a).state)
  have p16 : At (a := a) load u16 34 := r15.2
  have v16 : HasWord u16 10 ((buffers a).state) := word_set (validReg _ (by decide)) _
  have r16 := one_addi e p16 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister])
    _ (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 80 rfl
  let u17 := regStep load.actualEntry 34 u16 12 (frameBase (buffers a) + 80)
  have p17 : At (a := a) load u17 36 := r16.2
  have v17 : HasWord u17 12 (frameBase (buffers a) + 80) := word_set (validReg _ (by decide)) _
  refine ⟨u17,?_,⟨c.frame.mem p17.frame rfl,view,spill,
    ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), ((((v13.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((v14.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), (((((v12.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,
    by rw [e.entry]; exact p17.pc,(v16.regKeep (by decide)), ((v15.regKeep (by decide)).regKeep (by decide)), v17⟩
  have run := (((((r11.1.append r12.1).append r13.1).append r14.1).append r15.1).append r16.1)
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  rw [connectLog,e.entry]
  exact run

end Quic.OnOpenStream.RISCV64

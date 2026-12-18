import Proofs.QuicFrameCloseRISCV64Push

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

structure Control (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))
  state : HasWord s 9 ((buffers a).state)
  now : HasWord s 18 ((buffers a).now)
  request : HasWord s 19 (a.b.request)

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 34, 2, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 36) ∧
      HasWord t 10 (a.b.packet) ∧
      HasWord t 11 (a.b.request) ∧
      HasWord t 12 (frameBase a.b + 112) := by
  obtain ⟨view,spill⟩ := c.saving.done
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have packet : HasWord s 10 (buffers a).packet := by
    change s.regs.get? .x10 = some (buffers a).packet
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.packet
  have request : HasWord s 11 (buffers a).request := by
    change s.regs.get? .x11 = some (buffers a).request
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.request
  have state : HasWord s 12 (buffers a).state := by
    change s.regs.get? .x12 = some (buffers a).state
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.state
  have now : HasWord s 13 (buffers a).now := by
    change s.regs.get? .x13 = some (buffers a).now
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.clock
  have r14 := one_add e p14 (by decide) (lhs := 0) (rhs := 12) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl state rfl
  dsimp only at r14
  rw [BitVec.zero_add] at r14
  let u15 := regStep load.actualEntry 28 s 9 ((buffers a).state)
  have p15 : At (a := a) load u15 30 := r14.2
  have v15 : HasWord u15 9 ((buffers a).state) := word_set (validReg _ (by decide)) _
  have r15 := one_add e p15 (by decide) (lhs := 0) (rhs := 13) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (now.regKeep (by decide)) rfl
  dsimp only at r15
  rw [BitVec.zero_add] at r15
  let u16 := regStep load.actualEntry 30 u15 18 ((buffers a).now)
  have p16 : At (a := a) load u16 32 := r15.2
  have v16 : HasWord u16 18 ((buffers a).now) := word_set (validReg _ (by decide)) _
  have r16 := one_add e p16 (by decide) (lhs := 0) (rhs := 11) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl ((request.regKeep (by decide)).regKeep (by decide)) rfl
  dsimp only at r16
  rw [BitVec.zero_add] at r16
  let u17 := regStep load.actualEntry 32 u16 19 ((buffers a).request)
  have p17 : At (a := a) load u17 34 := r16.2
  have v17 : HasWord u17 19 ((buffers a).request) := word_set (validReg _ (by decide)) _
  have r17 := one_addi e p17 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 112 rfl
  let u18 := regStep load.actualEntry 34 u17 12 (frameBase a.b + 112)
  have p18 : At (a := a) load u18 36 := r17.2
  have v18 : HasWord u18 12 (frameBase a.b + 112) := word_set (validReg _ (by decide)) _
  refine ⟨u18,?_,⟨c.frame.mem p18.frame rfl,view,spill,
      ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), (((v15.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), ((v16.regKeep (by decide)).regKeep (by decide)), (v17.regKeep (by decide))⟩,
      ?_, ((((packet.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), ((((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), v18⟩
  · have run := (((r14.1.append r15.1).append r16.1).append r17.1)
    simp only [observe,e.width,e.entry,List.cons_append,List.nil_append] at run
    rw [connectLog,e.entry]
    exact run
  · rw [e.entry]; exact p18.pc

end Quic.FrameClose.RISCV64

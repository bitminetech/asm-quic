import Proofs.QuicPeerStreamRISCV64Resumed

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

def statusLog (p : Buffers) : List Event :=
  [⟨p.entry + 152, 4, []⟩]

theorem created (e : Loaded load a) (c : Resumed a i s)
    (status : HasWord s 10 (0)) :
    ∃ t, Runs a (statusLog (buffers a)) s t ∧ Shifted a (bytes a s) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 154) ∧ HasWord t 18 (BitVec.ofNat 64 (initiator a.input)) ∧
      HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧ HasWord t 20 (BitVec.ofNat 64 i) ∧
      HasWord t 10 (0) := by
  have p56 := c.atPC e (off := 152) c.pc
  have br := one_branch e p56 (by decide) (lhs := 10) (rhs := 0) (target := 182)
    .ne 30 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl (pc_relative _ _ rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.holds .ne 0 0 = false := by decide
  simp only [test,if_true,Bool.false_eq_true,if_false] at br
  let u := skipStep load.actualEntry 152 s
  have h : At (a := a) load u 154 := br.2
  refine ⟨u,?_,⟨c.frame.mem h.frame rfl,c.view,c.spill,
    skip_keeps c.sp (by decide) (by decide),skip_keeps c.state (by decide) (by decide),skip_keeps c.output (by decide) (by decide),skip_keeps c.conn (by decide) (by decide),c.owner⟩,?_,
    skip_keeps c.bit (by decide) (by decide),skip_keeps c.limit (by decide) (by decide),skip_keeps c.current (by decide) (by decide),skip_keeps status (by decide) (by decide)⟩
  · have run := br.1
    simp only [observe,e.width] at run
    unfold statusLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact h.pc

theorem full (e : Loaded load a) (c : Resumed a i s)
    (status : HasWord s 10 (1)) :
    ∃ t, Runs a (statusLog (buffers a)) s t ∧ Shifted a (bytes a s) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 182) ∧ HasWord t 18 (BitVec.ofNat 64 (initiator a.input)) ∧
      HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧ HasWord t 20 (BitVec.ofNat 64 i) ∧
      HasWord t 10 (1) := by
  have p56 := c.atPC e (off := 152) c.pc
  have br := one_branch e p56 (by decide) (lhs := 10) (rhs := 0) (target := 182)
    .ne 30 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl (pc_relative _ _ rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.holds .ne 1 0 = true := by decide
  simp only [test,if_true,Bool.false_eq_true,if_false] at br
  let u := jumpStep load.actualEntry 152 s (address load.actualEntry 182)
  have h : At (a := a) load u 182 := br.2
  refine ⟨u,?_,⟨c.frame.mem h.frame rfl,c.view,c.spill,
    jump_keeps c.sp (by decide) (by decide),jump_keeps c.state (by decide) (by decide),jump_keeps c.output (by decide) (by decide),jump_keeps c.conn (by decide) (by decide),c.owner⟩,?_,
    jump_keeps c.bit (by decide) (by decide),jump_keeps c.limit (by decide) (by decide),jump_keeps c.current (by decide) (by decide),jump_keeps status (by decide) (by decide)⟩
  · have run := br.1
    simp only [observe,e.width] at run
    unfold statusLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact h.pc

def exhaustedLog (p : Buffers) : List Event :=
  [⟨p.entry + 182, 2, []⟩,
   ⟨p.entry + 184, 4, []⟩]

theorem exhausted (e : Loaded load a) (c : Shifted a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 182)) :
    ∃ t, Runs a (exhaustedLog (buffers a)) s t ∧ Publish a m t 1 0 := by
  have p66 := c.atPC e (off := 182) pc
  have r66 := one_addi e p66 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 1 rfl
  let u67 := regStep load.actualEntry 182 s 10 (1)
  have p67 : At (a := a) load u67 184 := r66.2
  have v67 : HasWord u67 10 (1) := word_set (validReg _ (by decide)) _
  have r67 := one_addi e p67 (by decide) (src := 0) (dst := 13)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 0 rfl
  let u68 := regStep load.actualEntry 184 u67 13 (0)
  have p68 : At (a := a) load u68 186 := r67.2
  have v68 : HasWord u68 13 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u68,?_,⟨c.frame.mem p68.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide))⟩,
    ((c.output.regKeep (by decide)).regKeep (by decide)),?_,(v67.regKeep (by decide)),v68⟩
  · have run := r66.1.append r67.1
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold exhaustedLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact p68.pc

end Quic.PeerStream.RISCV64

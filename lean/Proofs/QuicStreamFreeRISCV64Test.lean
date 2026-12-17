import Proofs.QuicStreamFreeRISCV64Control
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {q : Address}

variable {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}

theorem validReg (n : Nat) (h : n ∈ [1,2,5,6,7,8,9,10,11,12,18,19,20,21,22,23,24,25,26,27,31]) :
    ValidReg n := by simpa [ValidReg] using h

theorem Control.read (c : Control a m s) (e : Loaded load a) {d : Nat}
    (fit : d + 8 ≤ (buffers a).extent) :
    mappedBytes (mapping a s) (ptr (buffers a) d) 8 = BitVec.ofNat 64 (readLE m d 8) :=
  (mappedWord (s := s) (a := a) (e.geometry.stateWord fit) rfl).trans (c.view.read e.geometry fit)

theorem send_test (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 54))
    (value : BitVec.ofNat 64 (readLE m (a.input.layout.stream + 72) 8) = q) :
    ∃ t, Runs a (sendTest (buffers a) a.input.layout) s t ∧ Control a m t ∧
      HasWord t 10 q ∧ t.regs.get? .PC = some (address (buffers a).entry (if q = 0 then 84 else 60)) := by
  have fit : a.input.layout.stream + 72 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have aligned : (a.input.layout.stream + 72) % 8 = 0 := by
    have := (Layout_align a.input.layout).1
    omega
  have read := (c.read e fit).trans value
  have site : At (a := a) load s 54 := c.atPC e pc
  have run := one_load8 e site (by decide) (src := 18) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.stream 72 rfl
    (ptr (buffers a) (a.input.layout.stream + 72)) (ptr_add _ _ 72)
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at run
  rw [read] at run
  let u := regStep load.actualEntry 54 s 10 q
  have next : At (a := a) load u 58 := run.2
  have result : HasWord u 10 q := word_set (validReg _ (by decide)) _
  have branch := one_branch e next (by decide) (lhs := 10) (rhs := 0) (target := 84)
    .eq 26 q 0 (.inr (validReg _ (by decide))) (.inl rfl) result (by rfl) rfl
    (pc_relative _ _ (by rfl)) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  have log : sendTest (buffers a) a.input.layout =
      [observe (address load.actualEntry 54) 54 s,
       observe (address load.actualEntry 58) 58 u] := by
    simp only [sendTest, observe, e.width, reg18 c.stream, e.entry]
    rfl
  rw [log]
  by_cases z : q = 0
  · simp only [if_pos z, if_true] at branch ⊢
    refine ⟨_,run.1.append branch.1, c.transport branch.2.frame rfl ?_ ?_ ?_ ?_,
      jump_keeps result (by decide) (by decide), ?_⟩
    · exact jump_keeps (regStep_keeps c.sp (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact jump_keeps (regStep_keeps c.state (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact jump_keeps (regStep_keeps c.stream (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact jump_keeps (regStep_keeps c.conn (by decide) (by decide) (by decide)) (by decide) (by decide)
    · rw [e.entry]; exact branch.2.pc
  · simp only [if_neg z] at branch ⊢
    refine ⟨_,run.1.append branch.1, c.transport branch.2.frame rfl ?_ ?_ ?_ ?_,
      skip_keeps result (by decide) (by decide), ?_⟩
    · exact skip_keeps (regStep_keeps c.sp (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact skip_keeps (regStep_keeps c.state (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact skip_keeps (regStep_keeps c.stream (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact skip_keeps (regStep_keeps c.conn (by decide) (by decide) (by decide)) (by decide) (by decide)
    · rw [e.entry]; exact branch.2.pc

theorem receive_test (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 84))
    (value : BitVec.ofNat 64 (readLE m (a.input.layout.stream + 304) 8) = q) :
    ∃ t, Runs a (receiveTest (buffers a) a.input.layout) s t ∧ Control a m t ∧
      HasWord t 10 q ∧ t.regs.get? .PC = some (address (buffers a).entry (if q = 0 then 114 else 90)) := by
  have fit : a.input.layout.stream + 304 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have aligned : (a.input.layout.stream + 304) % 8 = 0 := by
    have := (Layout_align a.input.layout).1
    omega
  have read := (c.read e fit).trans value
  have site : At (a := a) load s 84 := c.atPC e pc
  have run := one_load8 e site (by decide) (src := 18) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.stream 304 rfl
    (ptr (buffers a) (a.input.layout.stream + 304)) (ptr_add _ _ 304)
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at run
  rw [read] at run
  let u := regStep load.actualEntry 84 s 10 q
  have next : At (a := a) load u 88 := run.2
  have result : HasWord u 10 q := word_set (validReg _ (by decide)) _
  have branch := one_branch e next (by decide) (lhs := 10) (rhs := 0) (target := 114)
    .eq 26 q 0 (.inr (validReg _ (by decide))) (.inl rfl) result (by rfl) rfl
    (pc_relative _ _ (by rfl)) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  have log : receiveTest (buffers a) a.input.layout =
      [observe (address load.actualEntry 84) 84 s,
       observe (address load.actualEntry 88) 88 u] := by
    simp only [receiveTest, observe, e.width, reg18 c.stream, e.entry]
    rfl
  rw [log]
  by_cases z : q = 0
  · simp only [if_pos z, if_true] at branch ⊢
    refine ⟨_,run.1.append branch.1, c.transport branch.2.frame rfl ?_ ?_ ?_ ?_,
      jump_keeps result (by decide) (by decide), ?_⟩
    · exact jump_keeps (regStep_keeps c.sp (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact jump_keeps (regStep_keeps c.state (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact jump_keeps (regStep_keeps c.stream (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact jump_keeps (regStep_keeps c.conn (by decide) (by decide) (by decide)) (by decide) (by decide)
    · rw [e.entry]; exact branch.2.pc
  · simp only [if_neg z] at branch ⊢
    refine ⟨_,run.1.append branch.1, c.transport branch.2.frame rfl ?_ ?_ ?_ ?_,
      skip_keeps result (by decide) (by decide), ?_⟩
    · exact skip_keeps (regStep_keeps c.sp (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact skip_keeps (regStep_keeps c.state (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact skip_keeps (regStep_keeps c.stream (by decide) (by decide) (by decide)) (by decide) (by decide)
    · exact skip_keeps (regStep_keeps c.conn (by decide) (by decide) (by decide)) (by decide) (by decide)
    · rw [e.entry]; exact branch.2.pc

end Quic.StreamFree.RISCV64

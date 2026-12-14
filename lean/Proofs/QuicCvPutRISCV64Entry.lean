import Proofs.QuicCvPutRISCV64Trail
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


theorem entryGate {l s} (e : Loaded l s) :
    let k := key l s
    Trail l s (events k gate) (if k.capacity < 154 then 316 else 12) k.role (read64 s k.output) [] := by
  let k := key l s
  let b := l.actualEntry
  let d := k.output
  let n := read64 s d
  let t := advance s.machine .x5 n (address b 4)
  let u := advance t .x6 154 (address b 8)
  have x : s.machine.regs.get? .x10 = some k.role := startReg e _ (by decide)
  have y : s.machine.regs.get? .x11 = some k.hash := startReg e _ (by decide)
  have z : s.machine.regs.get? .x12 = some d := startReg e _ (by decide)
  have pc : s.machine.regs.get? .PC = some (address b 0) := by simpa [address,atOffset,b] using e.pc
  have first : Executes [readAt b 0 d 8] s.machine t := by
    have zero : d + sign_extend (m := 64) (0 : BitVec 12) = d := BitVec.add_zero _
    have r := stepRead e .count rfl (frame_refl _ _) pc d (readX12 z) (runX12 z)
      (by rw [zero]; exact .inl ⟨rfl,.inl rfl⟩) (by rw [zero]; exact e.geometry.outputAligned)
    rw [zero] at r
    exact r
  have ft : MachineFrame s t := (MachineFrame.refl s).advance _ _ _ (by simp [ScratchRegister])
  have second : Executes [event b 4] t u :=
    stepAdd e .threshold rfl ft.1 (atAdvance _ _ _ _) 0 (runZero _ _)
  have fu : MachineFrame s u := ft.advance _ _ _ (by simp [ScratchRegister])
  have r5 : u.regs.get? .x5 = some n := by simp [u,t,advance,read_put_other,read_put]
  have r6 : u.regs.get? .x6 = some 154 := by simp [u,advance,read_put_other,read_put]
  have br := stepBranch e .short fu.1 (atAdvance _ _ _ _) n 154 (runX5 r5) (runX6 r6)
  have dest : (if branchTest .BLTU n 154 then address b 316 else address b (8+4)) =
      address b (if k.capacity < 154 then 316 else 12) := by
    change (if decide (k.capacity < 154) then _ else _) = _
    by_cases h : k.capacity < 154 <;> simp [h]
  rw [dest] at br
  refine ⟨_,first.append (second.append br),fu.pcs _,atSetPCs _ _,?_,?_,?_,?_,Writes.empty⟩
  all_goals simp [setPCs,u,t,advance,read_put_other,read_put,x,y,z,d,k,n]

theorem selectRole {l s} (e : Loaded l s) {es old bs}
    (h : Trail l s es 124 (key l s).role old bs) :
    let k := key l s
    Trail l s (es ++ [readAt l.actualEntry 124 k.role 8,event l.actualEntry 128])
      (if k.server then 132 else 164) (read64 s k.role) old bs := by
  obtain ⟨t,pre,fr,pc,x,y,z,r5,w⟩ := h
  let k := key l s
  let b := l.actualEntry
  let a := k.role
  let n := read64 s a
  let u := advance t .x10 n (address b 128)
  have first : Executes [readAt b 124 a 8] t u := by
    have zero : a + sign_extend (m := 64) (0 : BitVec 12) = a := BitVec.add_zero _
    have r := stepRead e .role rfl fr.1 pc a (readX10 x) (runX10 x)
      (by rw [zero]; exact .inl ⟨rfl,.inr rfl⟩) (by rw [zero]; exact e.geometry.roleAligned)
    rw [zero,mappedRole e fr] at r
    exact r
  have fu : MachineFrame s u := fr.advance _ _ _ (by simp [ScratchRegister])
  have r10 : u.regs.get? .x10 = some n := by simp [u,advance,read_put_other,read_put]
  have br := stepBranch e .client fu.1 (atAdvance _ _ _ _) n 0 (runX10 r10) (runZero _)
  have dest : (if branchTest .BEQ n 0 then address b 164 else address b (128+4)) =
      address b (if k.server then 132 else 164) := by
    change _ = address b (if n != 0 then 132 else 164)
    by_cases h : n = 0#64 <;> simp [branchTest,h]
  rw [dest] at br
  refine ⟨_,pre.append (first.append br),fu.pcs _,atSetPCs _ _,?_,?_,?_,?_,w⟩
  all_goals simp [setPCs,u,advance,read_put_other,read_put,y,z,r5,n,a,k]

end Quic.CvPut.RISCV64

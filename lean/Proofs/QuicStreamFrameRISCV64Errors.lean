import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ExitAt

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

theorem smallExit (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 386) :
    ∃ t, Route engine .linuxRV a.b c ((smallLog a.b).map Observation.step) s t ∧
      Ready (origin := t) l a t ∧ HasWord t 10 1 ∧
      bytes a t = bytes a s := by
  obtain ⟨li,pc⟩ := one_addi e h.pc (src := 0) (dst := 10) (by decide +kernel)
    (inst386 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep l.actualEntry 386 s 10 1
  change At (a := a) l u 388 s at pc
  have result : HasWord u 10 1 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jmp,done⟩ := one_jal e pc (dest := 392) (by decide +kernel)
    (inst388 u (e.controls _ pc.frame).2.1) 4 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 388 u (address l.actualEntry 392)
  have path : Path engine .linuxRV a.b (smallLog a.b) s t := by
    rw [smallLog,e.located.entry]
    exact li.path.append jmp.path
  exact ⟨_,.block path (smallScope e),⟨done.reset,jump_keeps sp (by decide) (by decide),h.bank⟩,
    jump_keeps result (by decide) (by decide),rfl⟩

theorem invalidExit (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 390) :
    ∃ t, Route engine .linuxRV a.b c ((invalidLog a.b).map Observation.step) s t ∧
      Ready (origin := t) l a t ∧ HasWord t 10 2 ∧
      bytes a t = bytes a s := by
  obtain ⟨li,pc⟩ := one_addi e h.pc (src := 0) (dst := 10) (by decide +kernel)
    (inst390 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep l.actualEntry 390 s 10 2
  change At (a := a) l u 392 s at pc
  have result : HasWord u 10 2 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have path : Path engine .linuxRV a.b (invalidLog a.b) s u := by
    rw [invalidLog,e.located.entry]
    exact li.path
  exact ⟨_,.block path (invalidScope e),⟨pc.reset,sp,h.bank⟩,
    result,rfl⟩

end Quic.StreamFrame.RISCV64

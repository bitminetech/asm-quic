import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64MarkRun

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
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q} {t : RAMMachine}

theorem AtMark.back (h : AtMark a fit s) (e : Loaded l a) (w : MarkPost a s t) :
    ToReport l a fit t := by
  have g := e.geometry
  have ok : canWrite a.b (a.b.packet+40) 8 := ⟨by decide,g.flagAlign,.inl g.flagRange⟩
  let val := Elicit.mark a.b.q.gate.packetFlags.toBitVec
  have patchEq : t.mem = (patch s (a.physical (a.b.packet+40)) 8 val).mem := w.store
  have mem : bytes a t = written (bytes a s) (a.b.packet+40) val := by
    rw [bytes_mem_congr patchEq]
    exact store_bytes e (subvalid g.record g.flagRange) ok val
  have effect := markEffect g mem (by
    intro i hi
    rw [byteView,rvByte,mappedRead,StreamRead.address,e.writeLinear _ _ ok i hi,w.flags i hi]
    rfl)
  have kept := h.keep.packet g effect.recordOnly
  have pc : t.regs.get? .PC = some (address l.actualEntry 364) := by
    rw [← e.located.entry];exact w.pc
  have f : CallFrame a t t := by
    refine ⟨?_,?_,h.frame.retains.trans ?_,.refl _⟩
    · intro r no
      refine (h.frame.regs r no).trans (w.regs r ?_ ?_ ?_ ?_).symm
      all_goals intro eq;subst r;exact no (by simp [duringCall,volatileReg,ScratchRegister])
    · intro i live
      exact (h.frame.ram _ live).trans (w.frame i (fun j hj eq => addApart e ok j hj (eq ▸ live))).symm
    · intro i live
      rw [w.store]
      exact patchResident _ _ _ i live
  refine ⟨⟨⟨pc,f⟩,?_,kept.bank⟩,h.record.mark g effect,?_,?_,?_,w.status⟩
  · unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    simpa [childSP,Quic.Put24.Contract.Profile.stack] using h.sp
  · unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact h.report
  · unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact h.count
  · unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact h.total

end Quic.StreamFrame.RISCV64

import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64AddEffect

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

structure AfterAdd (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) : Prop where
  exitAt : ExitAt l a t 356
  record : Recorded .linuxRV a.b fit (bytes a a.initial) (bytes a t)
  keep : Retained .linuxRV a.b fit (bytes a t) (saved a.initial)
  packet : HasWord t 21 a.b.packet
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)

theorem AtAdd.back (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) :
    AfterAdd l a fit (AddRef.RISCV64.returned (addArgs a s)) := by
  let c := addArgs a s
  let u := AddRef.RISCV64.returned c
  obtain ⟨grant,_⟩ := h.granted e z
  obtain ⟨write,frame⟩ := h.effect e z (AddRef.RISCV64.fetched_retirement grant)
  have saved := h.stage.keep.packet e.geometry frame
  have pc : u.regs.get? .PC = some (address l.actualEntry 356) := by
    rw [← e.located.entry];exact AddRef.RISCV64.returned_pc c
  refine ⟨⟨⟨pc,h.platform e z⟩,?_,saved.bank⟩,h.stage.ready.append e.geometry write frame,
    saved,?_,?_,?_,?_⟩
  · unfold HasWord
    rw [if_neg (by decide),AddRef.RISCV64.returned_regs _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa [childSP,Quic.Put24.Contract.Profile.stack] using h.sp
  · unfold HasWord
    rw [if_neg (by decide),AddRef.RISCV64.returned_regs _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.packet
  · unfold HasWord
    rw [if_neg (by decide),AddRef.RISCV64.returned_regs _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.report
  · unfold HasWord
    rw [if_neg (by decide),AddRef.RISCV64.returned_regs _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.count
  · unfold HasWord
    rw [if_neg (by decide),AddRef.RISCV64.returned_regs _ _ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.total

end Quic.StreamFrame.RISCV64

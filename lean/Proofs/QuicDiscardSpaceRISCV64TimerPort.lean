import Expected.QuicDiscardSpaceRISCV64TimerEnv
import Proofs.QuicDiscardSpaceRISCV64TimerFinish
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

theorem TimerStart.enter_timer (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u) := by
  obtain ⟨pc,ra⟩ := timer_target e u
  refine h.admit_timer e env.backed env.image ?_
  apply env.platform s h.fixed (h.pc.trans (congrArg some pc.symm)) h.sp_eq
    ((show s.regs.get? .x1 = some _ from h.link).trans (congrArg some ra.symm)) h.conn h.now
  obtain ⟨x,y,hx,hy⟩ := h.timerRegs
  intro i
  match i with
  | 0 => exact ⟨_,h.link⟩
  | 1 => exact ⟨_,hx⟩
  | 2 => exact ⟨_,h.oldSpace⟩
  | 3 => exact ⟨_,hy⟩
  | 4 => exact ⟨_,h.oldConn⟩

end Quic.DiscardSpace.Machine.RISCV64

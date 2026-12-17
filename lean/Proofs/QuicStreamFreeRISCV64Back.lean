import Proofs.QuicStreamFreeRISCV64Execute
import Proofs.QuicStreamFreeRISCV64Test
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

variable {m : Bytes} {rx : Bool}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem empty_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.loop rx)))
    (empty : readLE m (headPos a.input.layout rx) 8 = 0) :
    ∃ t, Runs a (trace (publicKey a.input) (.empty rx)) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (position (buffers a) (afterLoop rx)) := by
  cases rx
  · obtain ⟨t,run,next,_,dest⟩ := send_test e c pc (q := 0) (by
      change readLE m (a.input.layout.stream + 72) 8 = 0 at empty
      rw [empty]; rfl)
    exact ⟨t,run,next,dest⟩
  · obtain ⟨t,run,next,_,dest⟩ := receive_test e c pc (q := 0) (by
      change readLE m (a.input.layout.stream + 304) 8 = 0 at empty
      rw [empty]; rfl)
    exact ⟨t,run,next,dest⟩

theorem repeat_loop (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some ((heapArgs (buffers a) rx).continuation)) :
    ∃ t, Runs a (if rx then receiveBack (buffers a) else sendBack (buffers a)) s t ∧
      Control a m t ∧ t.regs.get? .PC = some (position (buffers a) (.loop rx)) := by
  cases rx
  · have ready : At (a := a) load s 82 := c.atPC e pc
    obtain ⟨step,next⟩ := one_jal e ready (by decide) (dest := 54) (-28) rfl
      (pc_relative _ _ (by rfl)) (by decide)
    have log : sendBack (buffers a) = [observe (address load.actualEntry 82) 82 s] := by
      simp only [sendBack, observe, e.width,e.entry]
      rfl
    refine ⟨_,Eq.mp (congrArg (fun es => Runs a es s _) log.symm) step,
      c.transport next.frame rfl ?_ ?_ ?_ ?_, ?_⟩
    · exact jump_keeps c.sp (by decide) (by decide)
    · exact jump_keeps c.state (by decide) (by decide)
    · exact jump_keeps c.stream (by decide) (by decide)
    · exact jump_keeps c.conn (by decide) (by decide)
    · change _ = some (address (buffers a).entry 54)
      rw [e.entry]
      exact next.pc
  · have ready : At (a := a) load s 112 := c.atPC e pc
    obtain ⟨step,next⟩ := one_jal e ready (by decide) (dest := 84) (-28) rfl
      (pc_relative _ _ (by rfl)) (by decide)
    have log : receiveBack (buffers a) = [observe (address load.actualEntry 112) 112 s] := by
      simp only [receiveBack, observe, e.width,e.entry]
      rfl
    refine ⟨_,Eq.mp (congrArg (fun es => Runs a es s _) log.symm) step,
      c.transport next.frame rfl ?_ ?_ ?_ ?_, ?_⟩
    · exact jump_keeps c.sp (by decide) (by decide)
    · exact jump_keeps c.state (by decide) (by decide)
    · exact jump_keeps c.stream (by decide) (by decide)
    · exact jump_keeps c.conn (by decide) (by decide)
    · change _ = some (address (buffers a).entry 84)
      rw [e.entry]
      exact next.pc

end Quic.StreamFree.RISCV64

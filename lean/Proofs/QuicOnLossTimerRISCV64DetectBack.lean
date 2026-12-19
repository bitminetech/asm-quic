import Proofs.QuicOnLossTimerRISCV64DetectRun
import Proofs.QuicDetectLossRISCV64
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.RISCV64.Invocation} {es : DetectLog}

structure Detected (a : Invocation) (s : RAMMachine) (r : Ring) (n : Nat) : Prop
    extends Base a s 92 where
  state : HasWord s 22 a.b.state
  conn : HasWord s 9 a.b.connection
  shape : RingShape a.b r n (nodeData a.b (bytes a s))

theorem Detection.keep (d : Detection z x r s b es t) (j : Register)
    (fixed : ¬ DetectLoss.Machine.RISCV64.scratchReg j) : s.regs.get? j = t.regs.get? j := by
  rw [← d.context.initial]
  exact d.completed.abi.regs j fixed

theorem Detection.fixed (d : Detection z x r s b es t) (f : CallFrame a s) :
    CallFrame a t := by
  refine ⟨?_,?_,?_,f.present.transport ?_⟩
  · intro j hj
    refine (f.regs j hj).trans (d.keep _ ?_)
    intro bad
    apply hj
    simp only [DetectLoss.Machine.RISCV64.scratchReg,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [duringCall,volatileReg,ScratchRegister]
  · intro i hi
    refine (f.ram i hi).trans ?_
    rw [← d.context.initial]
    exact d.completed.abi.footprint i (d.context.footprint.symm ▸ hi)
  · intro i hi
    apply d.completed.abi.retains
    rw [d.context.initial]
    exact f.retains i hi
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact d.keep _ (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)

theorem Detection.frame (d : Detection z x r s b es t) (e : Loaded load a) :
    ∀ v : Address, ¬ timerWrite .linuxRV a.b v → bytes a t v.toNat = bytes a s v.toNat := by
  have wr := d.completed.abi.writes
  unfold DetectLoss.Machine.RISCV64.bytes at wr
  rw [d.context.initial,d.context.storage,d.context.physical] at wr
  exact fun v free => wr v (fun hit => free (e.geometry.detectMutable hit))

theorem Detection.back (d : Detection z x r s b es t) (e : Loaded load a)
    (h : DetectStart a q s) (c : DetectSaved a s) (data : LossInput .linuxRV a.b q x r (original a)) :
    Detected a t r x.occupied.length := by
  have wr := d.frame e
  have spill : Spill (saveBase a.b) (saved a) (bytes a t) := by
    apply timer_spill e.geometry (save_cell e) _ c.bank
    · exact wr
    · intro i hi
      change i < 10 at hi
      have cell := e.geometry.frameSlot (n := 8) (save_position a i)
        (by rw [show Registered.frame .linuxRV = 144 by rfl]; omega)
        (by decide) (by omega)
      rw [cell.2.1]
      exact Nat.le_add_right _ _
  have shape := detectorShape e.geometry h.args data d.effect
  have ret := d.completed.abi
  have pc := ret.pc
  rw [d.context.storage] at pc
  have frame : Framed a t := ⟨d.fixed h.framed.1,fun v free =>
    (wr v (fun hit => (timer_allowed hit).elim free.1 free.2)).trans (h.framed.2 v free)⟩
  refine ⟨⟨⟨?_,frame.1⟩,?_,spill,frame⟩,?_,?_,shape⟩
  · rw [e.caller,← e.entry];exact pc
  · exact (d.keep .x2 (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)).symm.trans h.sp
  · exact (d.keep .x22 (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)).symm.trans c.state
  · exact (d.keep .x9 (by unfold DetectLoss.Machine.RISCV64.scratchReg;decide)).symm.trans c.conn

end Quic.OnLossTimer.RISCV64

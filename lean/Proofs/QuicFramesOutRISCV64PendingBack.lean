import Proofs.QuicFramesOutRISCV64PendingRun

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


variable {t : RAMMachine}

theorem pendingBack (act : Active l a s (callOffset .pending) 0) (e : Loaded l a) (z : PendingImage a) :
    let u := callStep l.actualEntry (callOffset .pending) (a.b.child .pending) s
    AtPending a u → PendingEvidence a z u t → Opened l a t 136 := by
  intro u h done
  have g := e.geometry
  have addr : scratchAt .linuxRV a.b 16 = cell .linuxRV a.b 128 := by
    rfl
  have wr : writes .linuxRV a.b (scratchAt .linuxRV a.b 16) 8 :=
    .inr (.inr (.inr (.inr (g.sharedWord (by decide)))))
  have ok := h.writable e
  have memory : t.mem = (patch u (a.physical (scratchAt .linuxRV a.b 16)) 8 (pendingValue a.b (bytes a a.initial))).mem := done.mem
  have patching := patch_frame e u _ _ (pendingValue a.b (bytes a a.initial)) ok
  have keep := done.abi.2.1
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans
      (keep r (fun h => hr (.inl (.inl h))) (fun h => hr (.inl (.inr (.inl h))))),
      fun i hi => (h.frame.ram i hi).trans (done.abi.2.2 i (z.protect i hi)),?_,?_⟩
    · intro i hi
      rw [memory];exact patching.retains i (h.frame.retains i hi)
    · intro r saved hr
      have valid : ¬ ScratchRegister r ∧ r ≠ .x31 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
        rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [ScratchRegister]
      have eq : u.regs.get? r = t.regs.get? r := keep r valid.1 valid.2
      rw [← eq]
      exact h.frame.present r saved hr
  have mem : bytes a t = written (bytes a u) (scratchAt .linuxRV a.b 16) (pendingValue a.b (bytes a a.initial)) := by
    rw [bytes_mem_congr memory]
    exact store_bytes e (g.writeValid wr) ok _
  have pc : t.regs.get? .PC = some (address l.actualEntry 136) := by
    rw [address,← e.located.entry]
    exact done.abi.1.trans (congrArg some (queryReturn e))
  have savedReg (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : ¬ ScratchRegister (xreg i) ∧ xreg i ≠ .x31) : HasWord t i v := by
    have eq : u.regs.get? (xreg i) = t.regs.get? (xreg i) := keep _ ok.1 ok.2
    unfold HasWord at *
    rw [← eq]
    exact src
  rw [addr] at mem
  have bank := h.bank.drop.drop.push (i := 128) (w := pendingValue a.b (bytes a a.initial)) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have top : HasWord t 2 (a.b.fp .linuxRV) := by
    have eq := savedReg _ _ h.sp (by unfold ScratchRegister;decide)
    simpa [childSP,Profile.stack] using eq
  exact ⟨⟨⟨pc,frame⟩,top,
    savedReg _ _ (act.arena.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.packet.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.connection.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.cursor.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.limit.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.report.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.sprec.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.space.callKeep (by decide)) (by unfold ScratchRegister;decide),
    savedReg _ _ (act.start.callKeep (by decide)) (by unfold ScratchRegister;decide)⟩,bank.drop⟩

end Quic.FramesOut.RISCV64

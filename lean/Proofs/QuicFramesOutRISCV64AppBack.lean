import Proofs.QuicFramesOutRISCV64AppEvidence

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

open Quic.TPRead.Registered (readsImage)

variable {t : RAMMachine} {q : Quic.FramesOut.State} {d : AppMap .linuxRV}

theorem appBack (act : Active l a s (callOffset .application) q.app.wire.length) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset .application) (a.b.child .application) s
    AtApp a m q u → AppEvidence a d q u t → Active l a t 850 q.app.wire.length := by
  intro u h done
  have g := e.geometry
  have keep := done.abi.2.1
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans (keep r (fun h => hr (.inl h))),
      fun i hi => (h.frame.ram i hi).trans (done.abi.2.2.1 i (.inl hi)),
      fun i hi => done.abi.2.2.2 i (h.frame.retains i hi),?_⟩
    intro j saved hr
    have valid : ¬ AppFrames.RISCV64.volatileReg j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [AppFrames.RISCV64.volatileReg,ScratchRegister]
    have eq : u.regs.get? j = t.regs.get? j := keep j valid
    rw [← eq]
    exact h.frame.present j saved hr
  have pc : t.regs.get? .PC = some (address l.actualEntry 850) := by
    rw [address,← e.located.entry]
    exact done.abi.1
  have savedReg (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : ¬ AppFrames.RISCV64.volatileReg (xreg i)) : HasWord t i v := by
    have eq : u.regs.get? (xreg i) = t.regs.get? (xreg i) := keep _ ok
    unfold HasWord at *
    rw [← eq]
    exact src
  have top : HasWord t 2 (a.b.fp .linuxRV) := by
    have eq := savedReg _ _ h.sp (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide)
    simpa [childSP,Profile.stack] using eq
  exact ⟨⟨pc,frame⟩,top,
    savedReg _ _ (act.arena.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.packet.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.connection.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.cursor.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.limit.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.report.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.sprec.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.space.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.start.callKeep (by decide)) (by unfold AppFrames.RISCV64.volatileReg ScratchRegister;decide)⟩

end Quic.FramesOut.RISCV64

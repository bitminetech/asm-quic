import Proofs.QuicPacketBuildRISCV64FramesEvidence

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

variable {t : RAMMachine} {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV}

theorem framesBack (act : Active l a s (callOffset .frames) a.b.cursor) (e : Loaded l a)
    (sprec : HasWord s 24 a.b.sprec) :
    let u := callStep l.actualEntry (callOffset .frames) (a.b.child .frames) s
    AtFrames a m xs gap u → FramesEvidence a d u t → Active l a t 466 a.b.cursor ∧ HasWord t 24 a.b.sprec := by
  intro u h done
  have g := e.geometry
  have keep := done.abi.2.1
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans (keep r (fun h => hr (.inl h))),
      fun i hi => (h.frame.ram i hi).trans (done.abi.2.2.1 i (.inl hi)),
      fun i hi => done.abi.2.2.2 i (h.frame.retains i hi),?_⟩
    intro j saved hr
    have valid : ¬ FramesOut.RISCV64.volatileReg j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [FramesOut.RISCV64.volatileReg,ScratchRegister]
    have eq : u.regs.get? j = t.regs.get? j := keep j valid
    rw [← eq]
    exact h.frame.present j saved hr
  have pc : t.regs.get? .PC = some (address l.actualEntry 466) := by
    rw [address,← e.located.entry]
    exact done.abi.1
  have savedReg (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : ¬ FramesOut.RISCV64.volatileReg (xreg i)) : HasWord t i v := by
    have eq : u.regs.get? (xreg i) = t.regs.get? (xreg i) := keep _ ok
    unfold HasWord at *
    rw [← eq]
    exact src
  have top : HasWord t 2 (a.b.fp .linuxRV) := by
    have eq := savedReg _ _ h.sp (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide)
    simpa [childSP,Profile.stack] using eq
  exact ⟨⟨⟨pc,frame⟩,top,
    savedReg _ _ (act.arena.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.packet.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.connection.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.cursor.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.output.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide),
    savedReg _ _ (act.space.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide)⟩,
    savedReg _ _ (sprec.callKeep (by decide)) (by unfold FramesOut.RISCV64.volatileReg ScratchRegister;decide)⟩

end Quic.PacketBuild.RISCV64

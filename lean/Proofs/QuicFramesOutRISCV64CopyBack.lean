import Proofs.QuicFramesOutRISCV64CopyRun
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


variable {t : RAMMachine} {d : Nat}

theorem copyBack (e : Loaded l a) (act : Active l a s 696 d) :
    let u := callStep l.actualEntry (callOffset .cryptoCopy) (a.b.child .copy) s
    AtCopy a q n u → CopyDone a q n u t → Active l a t 700 d := by
  intro u h done
  have g := e.geometry
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b .cryptoCopy = continuation (a.calls (copySite .linuxRV)) := resume_eq e _
  rw [← link] at pc
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans (done.frame.1 r fun bad => hr (.inl (.inl bad))),
      fun i hi => (h.frame.ram i hi).trans (done.frame.2 i hi),
      fun i hi => done.frame.retains i (h.frame.retains i hi),?_⟩
    intro r mem first
    have present := h.frame.present r mem first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)] <;> exact present
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,frame⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord u 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 9 _ := act.connection.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 19 _ := act.cursor.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 20 _ := act.limit.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 24 _ := act.sprec.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 18 _ := act.space.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 22 _ := act.start.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep

end Quic.FramesOut.RISCV64

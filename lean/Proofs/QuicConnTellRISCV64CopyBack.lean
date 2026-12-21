import Proofs.QuicConnTellRISCV64CopyRun
import Proofs.QuicConnTellMoved

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes} {q : Move} {n : Nat} {t : RAMMachine} {slots : List (Nat × Address)}

theorem copyBack (e : Loaded l a) (act : Active l a s (callOffset (copyCall q.key)))
    {record : Address} (ptr : HasWord s 18 record) :
    let u := callStep l.actualEntry (callOffset (copyCall q.key)) (a.b.child .copy) s
    AtCopy a q n u → CopyDone a q n u t → Installed .linuxRV a.b m (bytes a u) slots →
      Active l a t (callOffset (copyCall q.key) + 4) ∧
      Installed .linuxRV a.b (copiedBytes q n m) (bytes a t) slots ∧
      HasWord t 18 record := by
  intro u h done bank
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := done.witness
  have link : resume a.b (copyCall q.key) = continuation (a.calls (copySite .linuxRV q.key)) := by
    rw [resume_eq e,copyIndex]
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
  refine ⟨⟨⟨pc,frame⟩,?_,?_,?_,?_,?_⟩,bank.copy e.geometry h.room done.memory,?_⟩
  · have keep : HasWord u 2 _ := act.sp.callKeep (by decide)
    change HasWord t 2 _
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 25 _ := act.arena.callKeep (by decide)
    change HasWord t 25 _
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 26 _ := act.actions.callKeep (by decide)
    change HasWord t 26 _
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 19 _ := act.reserve.callKeep (by decide)
    change HasWord t 19 _
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 9 _ := act.connection.callKeep (by decide)
    change HasWord t 9 _
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep
  · have keep : HasWord u 18 _ := ptr.callKeep (by decide)
    change HasWord t 18 _
    unfold HasWord
    rw [if_neg (by decide),done.regs _ (by unfold Quic.Copy.RISCV64.CopyScratch;decide)]
    exact keep

end Quic.ConnTell.RISCV64

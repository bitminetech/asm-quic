import Proofs.QuicStreamTellRISCV64CreditFrame
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditBack {log : CreditLog} (e : Loaded l a) (act : Active l a s (callOffset .credit)) :
    let u := callStep l.actualEntry (callOffset .credit) (a.b.child .credit) s
    AtCredit a m u → creditWitness a u t log →
    creditPublic a u = creditKey .linuxRV a.b a.calls q state →
    Quic.StreamCredit.Completed Quic.StreamCredit.RISCV64.registered (a.calls (creditSite .linuxRV)) (creditGuest a u) log {creditGuest a u with machine := t} →
      Active l a t (callOffset .credit + 4) := by
  intro u k w key done
  have saved := creditFrame w done
  have pc : t.regs.get? .PC = some (Quic.StreamCredit.returnPC (a.calls (creditSite .linuxRV))) := done.abi.1
  rw [creditResume] at pc
  have link : resume a.b .credit = continuation (a.calls (creditSite .linuxRV)) := resume_eq e _
  rw [← link] at pc
  have f := k.launched.frame
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (f.regs r hr).trans (saved.1 r fun bad => hr (.inl (.inl bad))),
      fun i hi => (f.ram i hi).trans (saved.2 i hi),
      fun i hi => saved.retains i (f.retains i hi),?_⟩
    intro r mem first
    have present := f.present r mem first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [← saved.1 _ (by simp [ScratchRegister])] <;> exact present
  rw [resume,e.located.entry] at pc
  have keep {n : Nat} {v : Address} (h : HasWord s n v) (ok : ¬ ScratchRegister (xreg n))
      (diff : xreg n ≠ xreg 1) : HasWord t n v := by
    have before : HasWord u n v := h.callKeep diff
    unfold HasWord at *
    rw [← saved.1 _ ok]
    exact before
  exact ⟨⟨pc,frame⟩,keep act.sp (by simp [xreg,ScratchRegister]) (by decide),
    keep act.arena (by simp [xreg,ScratchRegister]) (by decide),
    keep act.actions (by simp [xreg,ScratchRegister]) (by decide),
    keep act.stream (by simp [xreg,ScratchRegister]) (by decide),
    keep act.connection (by simp [xreg,ScratchRegister]) (by decide),
    keep act.freed (by simp [xreg,ScratchRegister]) (by decide)⟩

end Quic.StreamTell.RISCV64

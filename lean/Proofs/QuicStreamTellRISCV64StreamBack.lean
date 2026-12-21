import Proofs.QuicStreamTellRISCV64HandleSetup
import Proofs.QuicStreamTellRISCV64StreamExecute
import Proofs.QuicStreamTellListWrite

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

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : ConnHandleLog}

theorem HandleArgs.startStream (h : HandleArgs l a j.handleSite record s) (e : Loaded l a)
    (dst : inside a.b.list (record+16) 8) (aligned : (record+16).toNat % 8 = 0) :
    let u := callStep l.actualEntry (callOffset j.handleCall) (a.b.child j.handleCall.kind) s
    Launched a m slots j.handleCall u → AtStream a j.index u (record+16) := by
  intro u k
  have slot := h.slot
  have output := h.output
  rw [j.handleSlot] at slot
  rw [j.handleField] at output
  have ret := k.link
  rw [resume_eq e,j.handleIndex] at ret
  have pc := k.pc
  rw [j.handleKind] at pc
  exact ⟨k.frame.platform,pc,h.arena.callKeep (by decide),slot.callKeep (by decide),
    output.callKeep (by decide),k.sp,ret,dst,aligned⟩

theorem HandleArgs.backStream (h : HandleArgs l a j.handleSite record s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset j.handleCall) (a.b.child j.handleCall.kind) s
    Launched a m slots j.handleCall u → StreamReturn a u t j.index →
      Active l a t (callOffset j.handleCall + 4) ∧ (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  intro u launched done
  have pc := done.pc
  rw [← j.handleIndex,← resume_eq e] at pc
  have keep (r : Register) (saved : r ∈ [.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]) :
      t.regs.get? r = u.regs.get? r := by
    refine done.keep r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro eq;subst r;simp at saved
  have frame : CallFrame a t := by
    refine ⟨done.frame.regs,done.frame.ram,done.frame.retains,?_⟩
    intro r saved hr
    rw [keep r (List.mem_cons_of_mem _ saved)]
    exact launched.frame.present r saved hr
  have move (n : Nat) (v : Address) (src : HasWord s n v)
      (ok : xreg n ∈ [.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]) (away : xreg n ≠ .x1) : HasWord t n v := by
    unfold HasWord
    rw [keep _ ok]
    exact src.callKeep away
  refine ⟨?_,fun _ hv => move 19 _ hv (by decide) (by decide),
    fun _ hv => move 20 _ hv (by decide) (by decide),
    fun _ hv => move 21 _ hv (by decide) (by decide),
    fun _ hv => move 22 _ hv (by decide) (by decide),
    fun _ hv => move 23 _ hv (by decide) (by decide)⟩
  refine ⟨⟨?_,frame⟩,
    move _ _ h.active.sp (by decide) (by decide),
    move _ _ h.active.arena (by decide) (by decide),
    move _ _ h.active.actions (by decide) (by decide),
    move _ _ h.active.stream (by decide) (by decide),
    move _ _ h.active.connection (by decide) (by decide),
    move _ _ h.active.freed (by decide) (by decide)⟩
  rw [address,← e.located.entry]
  exact pc

end Quic.StreamTell.RISCV64

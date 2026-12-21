import Proofs.QuicStreamTellRISCV64ActionExecute
import Proofs.QuicStreamTellRISCV64RoomSetup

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

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine}

structure ActionArgs (l : Load .linuxRV) (a : Invocation) (j : NoticeSite) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset j.actionCall)
  actions : HasWord s 10 a.b.actions
  reserve : HasWord s 11 (cell .linuxRV a.b (actionArg .linuxRV))
  output : HasWord s 12 (cell .linuxRV a.b (actionOut .linuxRV))

theorem ActionArgs.start (h : ActionArgs l a j s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset j.actionCall) (a.b.child j.actionCall.kind) s
    Launched a m slots j.actionCall u → AtAction a u j.index := by
  intro u k
  have ret := k.link
  rw [resume_eq e,j.actionIndex] at ret
  have pc := k.pc
  rw [j.actionKind] at pc
  exact ⟨k.frame.platform,pc,h.actions.callKeep (by decide),h.reserve.callKeep (by decide),
    h.output.callKeep (by decide),k.sp,ret⟩

theorem ActionArgs.back (h : ActionArgs l a j s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset j.actionCall) (a.b.child j.actionCall.kind) s
    Launched a m slots j.actionCall u → ActionReturn a u t j.index →
      Active l a t (callOffset j.actionCall + 4) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  intro u launched done
  have pc := done.pc
  rw [← j.actionIndex,← resume_eq e] at pc
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (launched.frame.regs r hr).trans
      (done.keep r fun h => hr (.inl (.inl h))),done.frame.ram,done.frame.retains,?_⟩
    intro r saved hr
    have base := launched.frame.present r saved hr
    have valid : ¬ ScratchRegister r := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ScratchRegister]
    rw [← done.keep _ valid]
    exact base
  have keep (n : Nat) (v : Address) (src : HasWord s n v)
      (ok : ¬ ScratchRegister (xreg n) ∧ xreg n ≠ .x1) : HasWord t n v := by
    unfold HasWord
    rw [← done.keep _ ok.1]
    exact src.callKeep ok.2
  refine ⟨?_,fun _ src => keep 19 _ src (by simp [xreg,ScratchRegister]),
    fun _ src => keep 20 _ src (by simp [xreg,ScratchRegister]),
    fun _ src => keep 21 _ src (by simp [xreg,ScratchRegister]),
    fun _ src => keep 22 _ src (by simp [xreg,ScratchRegister]),
    fun _ src => keep 23 _ src (by simp [xreg,ScratchRegister])⟩
  refine ⟨⟨?_,frame⟩,
    keep _ _ h.active.sp (by simp [xreg,ScratchRegister]),
    keep _ _ h.active.arena (by simp [xreg,ScratchRegister]),
    keep _ _ h.active.actions (by simp [xreg,ScratchRegister]),
    keep _ _ h.active.stream (by simp [xreg,ScratchRegister]),
    keep _ _ h.active.connection (by simp [xreg,ScratchRegister]),
    keep _ _ h.active.freed (by simp [xreg,ScratchRegister])⟩
  rw [address,← e.located.entry]
  exact pc

end Quic.StreamTell.RISCV64

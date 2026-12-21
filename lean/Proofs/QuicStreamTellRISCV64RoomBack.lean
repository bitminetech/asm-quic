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

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

theorem RoomArgs.start (h : RoomArgs l a j s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset j.roomCall) (a.b.child j.roomCall.kind) s
    Launched a m slots j.roomCall u → AtRoom a u j.index := by
  intro u k
  have ret := k.link
  rw [resume_eq e,j.siteIndex] at ret
  have pc := k.pc
  rw [j.roomKind] at pc
  exact ⟨k.frame.platform,pc,h.actions.callKeep (by decide),h.reserve.callKeep (by decide),
    h.output.callKeep (by decide),k.sp,ret⟩

theorem RoomArgs.back (h : RoomArgs l a j s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset j.roomCall) (a.b.child j.roomCall.kind) s
    Launched a m slots j.roomCall u → RoomReturn a u t j.index q state es →
      Active l a t (callOffset j.roomCall + 4) := by
  intro u launched done
  have pc := done.pc
  rw [← j.siteIndex,← resume_eq e] at pc
  have resident := patch_frame e u _ _ (BitVec.ofNat 64 (room q state)) (roomWrite e.geometry)
  have returned : ResidentFrame a.footprint u t := by
    refine ⟨?_,?_,?_⟩
    · intro q away
      symm
      apply done.keep <;> intro eq <;> subst q <;> apply away <;> simp [ScratchRegister]
    · intro i hi
      rw [done.patch];exact resident.2 i hi
    · intro i hi
      rw [done.patch];exact resident.retains i hi
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (launched.frame.regs r hr).trans (returned.1 r fun h => hr (.inl (.inl h))),
      fun i hi => (launched.frame.ram i hi).trans (returned.2 i hi),
      fun i hi => returned.retains i (launched.frame.retains i hi),?_⟩
    intro r saved hr
    have base := launched.frame.present r saved hr
    have valid : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [done.keep _ valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2.1 valid.2.2.2.2.2]
    exact base
  have keep (n : Nat) (v : Address) (src : HasWord s n v)
      (ok : xreg n ≠ .PC ∧ xreg n ≠ .nextPC ∧ xreg n ≠ .x10 ∧ xreg n ≠ .x13 ∧
        xreg n ≠ .x14 ∧ xreg n ≠ .x15 ∧ xreg n ≠ .x1) : HasWord t n v := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := ok
    unfold HasWord
    rw [done.keep _ h0 h1 h2 h3 h4 h5]
    exact src.callKeep h6
  refine ⟨⟨?_,frame⟩,
    keep _ _ h.active.sp (by decide),
    keep _ _ h.active.arena (by decide),
    keep _ _ h.active.actions (by decide),
    keep _ _ h.active.stream (by decide),
    keep _ _ h.active.connection (by decide),
    keep _ _ h.active.freed (by decide)⟩
  rw [address,← e.located.entry]
  exact pc

end Quic.StreamTell.RISCV64

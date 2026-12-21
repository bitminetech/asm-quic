import Proofs.QuicConnTellRISCV64VisitSeen
import Proofs.QuicConnTellVisitBank

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {z : VisitLinks .linuxRV} {prior tx : List Nat} {x : Stream} {xs : List Stream}
    {t : RAMMachine} {v : Address} {m : Bytes} {slots : List (Nat × Address)}

theorem VisitArgs.back (args : VisitArgs l a s) (e : Loaded l a)
    (ptr : HasWord s 18 v) :
    let u := callStep l.actualEntry (callOffset .visit) (a.b.child .streamTell) s
    Launched a m slots .visit u →
    StreamTell.RISCV64.restores (visitInput a z u prior x xs tx) t →
    Active l a t 310 ∧ HasWord t 18 v := by
  intro u launched abi
  have pc : t.regs.get? .PC = some (visitReturn a.calls) := abi.1
  have ret : resume a.b .visit = visitReturn a.calls := resume_eq e .visit
  rw [← ret] at pc
  obtain ⟨_,kept,ram,retains⟩ := abi
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (launched.frame.regs r hr).trans (kept r fun h => hr (.inl h)),
      fun i hi => (launched.frame.ram i hi).trans (ram i (.inl hi)),
      fun i hi => retains i (launched.frame.retains i hi),?_⟩
    intro r saved hr
    have safe : ¬ StreamTell.RISCV64.volatileReg r := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at saved
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [StreamTell.RISCV64.volatileReg,ScratchRegister]
    rw [← kept _ safe]
    exact launched.frame.present r saved hr
  have keep (n : Nat) (w : Address) (h : HasWord s n w)
      (safe : ¬ StreamTell.RISCV64.volatileReg (xreg n) ∧ xreg n ≠ .x1) : HasWord t n w := by
    unfold HasWord
    rw [← kept _ safe.1]
    exact h.callKeep safe.2
  refine ⟨⟨⟨?_,frame⟩,keep _ _ args.active.sp ?_,keep _ _ args.active.arena ?_,
    keep _ _ args.active.actions ?_,keep _ _ args.active.reserve ?_,keep _ _ args.active.connection ?_⟩,
    keep _ _ ptr ?_⟩
  · rw [address,← e.located.entry];exact pc
  all_goals simp [xreg,StreamTell.RISCV64.volatileReg,ScratchRegister]

end Quic.ConnTell.RISCV64

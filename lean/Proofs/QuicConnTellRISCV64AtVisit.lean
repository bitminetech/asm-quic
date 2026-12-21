import Proofs.QuicConnTellRISCV64VisitRun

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

open Quic.HeapAlloc.Registered (offset_in)
variable {z : VisitLinks .linuxRV} {prior : List Nat} {x : Stream} {xs : List Stream}
    {q : Request} {c : Cursor} {tx : Nat → List Nat} {m : Bytes} {slots : List (Nat × Address)}

structure AtVisit (a : Invocation) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  pc : s.regs.get? .PC = some (a.b.child .streamTell)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (visitReturn a.calls)
  arena : HasWord s 10 a.b.arena
  request : HasWord s 11 (scratchAt .linuxRV a.b 16)
  actions : HasWord s 12 a.b.actions
  freed : HasWord s 13 (scratchAt .linuxRV a.b 40)

theorem VisitArgs.start (h : VisitArgs l a s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset .visit) (a.b.child .streamTell) s
    Launched a m slots .visit u → AtVisit a u := by
  intro u k
  have ret := k.link
  rw [resume_eq e] at ret
  exact ⟨k.frame,k.pc,k.sp,ret,h.arena.callKeep (by decide),h.request.callKeep (by decide),h.actions.callKeep (by decide),h.freed.callKeep (by decide)⟩

theorem AtVisit.fixed (k : AtVisit a s) : visitFixed a s :=
  k.frame.platform

theorem AtVisit.binding (k : AtVisit a s) (e : Loaded l a) :
    StreamTell.Registered.callerBinding (a.calls (visitSite .linuxRV)) (z.args a.b a.calls prior x xs)
      (mappedRead a.physical s)
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have full := k.frame.platform.lookupLinked e
  refine e.located.visitBinding e.link e.incoming.1 e.geometry full ?_ e.geometry.visitorStack
    (e.geometry.frameWord (visitFit _) (by decide))
  exact fun _ _ h i hi => e.executable _ (offset_in e.geometry.code h hi)


end Quic.ConnTell.RISCV64

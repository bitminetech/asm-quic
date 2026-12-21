import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64Launch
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

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

structure AtRelease (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (s : RAMMachine) : Prop where
  launched : Launched a m (releaseSlots .linuxRV a.b slots) .release s
  arena : s.regs.get? .x10 = some a.b.arena
  arg : s.regs.get? .x11 = some (cell .linuxRV a.b (sharedOffset .linuxRV))

def releaseBuffers (a : Invocation) (deps : Dependencies .linuxRV) (s : RAMMachine) :
    StreamFree.Registered.Buffers :=
  ⟨(a.calls (releaseSite .linuxRV)).actualEntry,deps.send.actualEntry,
    deps.conn.actualEntry,deps.index.actualEntry,deps.slot.actualEntry,
    reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩

def destructor (a : Invocation) (deps : Dependencies .linuxRV) (s : RAMMachine)
    (input : Resources (bytes a s) (releaseBuffers a deps s)) :
    Quic.StreamFree.RISCV64.Invocation :=
  ⟨s,(a.calls (releaseSite .linuxRV)),deps,a.b.extent,
    a.physical,a.footprint,input⟩

namespace AtRelease

variable (k : AtRelease a m slots s) (e : Loaded l a)

include k e

theorem args (deps : Dependencies .linuxRV) : releaseBuffers a deps s = (releaseArgs .linuxRV a.b a.calls deps) := by
  have link := k.launched.link
  rw [resume_eq e] at link
  have entry : (a.calls (releaseSite .linuxRV)).actualEntry = a.b.child .release := releaseTarget e.located
  have sp : s.regs.get? .x2 = some (childSP .linuxRV a.b) := k.launched.sp
  simp only [releaseBuffers,reg,k.arena,k.arg,sp,link,Option.getD_some,entry]
  rfl

theorem input (ok : ReleaseReady a.b initial m start q state tx top) (deps : Dependencies .linuxRV) :
    ∃ data : Resources (bytes a s) (releaseBuffers a deps s), StreamFree.Registered.publicKey data =
      releaseKey .linuxRV a.b a.calls deps tx state.queue top :=
  ok.resources e.geometry k.launched.bank (k.args e deps)

end AtRelease
end Quic.StreamTell.RISCV64

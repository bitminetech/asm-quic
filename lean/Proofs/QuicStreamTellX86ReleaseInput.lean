import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86Launch
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

structure AtRelease (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (s : Cpu) : Prop where
  launched : Launched a m (releaseSlots os.profile a.b slots) .release s
  arena : s.regs.rdi = a.b.arena
  arg : s.regs.rsi = (cell os.profile a.b (sharedOffset os.profile))

def releaseBuffers (a : Invocation os) (deps : Dependencies os.profile) (s : Cpu) :
    StreamFree.Registered.Buffers :=
  ⟨(releaseLoad os (a.calls (releaseSite os.profile))).actualEntry,(releaseCalls os deps).send.actualEntry,
    (releaseCalls os deps).conn.actualEntry,(releaseCalls os deps).index.actualEntry,(releaseCalls os deps).slot.actualEntry,
    s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.b.extent⟩

def destructor (a : Invocation os) (deps : Dependencies os.profile) (s : Cpu)
    (input : Resources (bytes s.mem) (releaseBuffers a deps s)) :
    Quic.StreamFree.X86_64.Invocation (releaseOS os) :=
  ⟨s,(releaseLoad os (a.calls (releaseSite os.profile))),(releaseCalls os deps),a.b.extent,
    a.readable,a.writable,a.executable,input⟩

namespace AtRelease

variable (k : AtRelease a m slots s) (e : Loaded l a)

include k e

theorem args (deps : Dependencies os.profile) : releaseBuffers a deps s = (releaseArgs os.profile a.b a.calls deps) := by
  have link := k.launched.link
  rw [resume_eq e] at link
  have entry : (a.calls (releaseSite os.profile)).actualEntry = a.b.child .release := releaseTarget e.located
  unfold releaseBuffers
  rw [k.arena,k.arg,link,k.launched.sp]
  cases os <;> simp only [releaseLoad,releaseCalls,Eq.ndrec,entry] <;> rfl

theorem input (ok : ReleaseReady a.b initial m start q state tx top) (deps : Dependencies os.profile) :
    ∃ data : Resources (bytes s.mem) (releaseBuffers a deps s), StreamFree.Registered.publicKey data =
      releaseKey os.profile a.b a.calls deps tx state.queue top :=
  ok.resources e.geometry k.launched.bank (k.args e deps)

end AtRelease
end Quic.StreamTell.X86_64

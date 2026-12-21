import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellX86HeapUnique
import Proofs.QuicHeapFreeX86
import Proofs.QuicStreamTellHeapFacts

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
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

structure AtHeap (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (off : Nat) (s : Cpu) : Prop where
  launched : Launched a m slots .releaseBlock s
  arena : s.regs.rdi = a.b.arena
  arg : s.regs.rsi = cell os.profile a.b (releaseSlot os.profile)
  value : (releaseSlot os.profile,BitVec.ofNat 64 off) ∈ slots
  small : off < 2^64

namespace AtHeap

variable (k : AtHeap a m slots off s) (e : Loaded l a)

theorem agree (k : AtHeap a m slots off s) (e : Loaded l a) :
    ∀ i < a.b.extent, bytes s.mem ((s.regs.rdi).toNat+i) = localBytes a.b m i := by
  rw [k.arena]
  exact k.launched.bank.view e.geometry

def child (k : AtHeap a m slots off s) (e : Loaded l a) (h : Heap (localBytes a.b m) a.b.extent) :
    Quic.HeapFree.X86_64.Invocation :=
  ⟨s,a.b.extent,StreamDropRx.viewHeap h (k.agree e),a.readable,a.writable,a.executable⟩

include k e

theorem args : Quic.HeapFree.X86_64.buffers (a.calls (heapSite os.profile)).actualEntry (k.child e h) =
    heapArgs os.profile a.b a.calls := by
  have link := k.launched.link
  rw [resume_eq e] at link
  change HeapFree.Registered.Buffers.mk _ (s.regs.rdi) (s.regs.rsi) (s.regs.rsp)
    (s.mem.readSize .q s.regs.rsp) a.b.extent = _
  rw [heapTarget e.located,k.arena,k.arg,link,k.launched.sp];rfl

theorem amount : HeapFree.Registered.offsetWord (bytes s.mem)
    (Quic.HeapFree.X86_64.buffers (a.calls (heapSite os.profile)).actualEntry (k.child e h)) = off := by
  rw [k.args e]
  exact k.launched.bank.releaseWord k.small k.value

theorem valid (pick : allocatedBlock h off = some block) :
    HeapFree.Registered.validOffset (bytes s.mem)
      (Quic.HeapFree.X86_64.buffers (a.calls (heapSite os.profile)).actualEntry (k.child e h)) (k.child e h).heap := by
  right
  refine ⟨block,?_⟩
  rw [k.amount e]
  exact pick

theorem key : HeapFree.Registered.publicKey (bytes s.mem)
    (Quic.HeapFree.X86_64.buffers (a.calls (heapSite os.profile)).actualEntry (k.child e h)) (k.child e h).heap =
      heapKey os.profile a.b a.calls h off := by
  unfold HeapFree.Registered.publicKey
  rw [k.amount e]
  change HeapFree.Registered.Public.mk _ off h.start h.top (· ∈ h.blocks) h.freeList = _
  rw [k.args e];rfl

theorem output {u : Bytes} (eq : u = HeapFree.Registered.outputBytes (bytes s.mem)
    (Quic.HeapFree.X86_64.buffers (a.calls (heapSite os.profile)).actualEntry (k.child e h)) (k.child e h).heap) :
    Installed os.profile a.b (freedMemory a.b h off) u slots := by
  apply k.launched.bank.released e.geometry h (k.launched.bank.view e.geometry)
  intro i
  rw [eq,HeapFree.Registered.outputBytes,k.amount e]
  change (if (s.regs.rdi).toNat ≤ i ∧ i < (s.regs.rdi).toNat+a.b.extent then
    HeapFree.after (StreamDropRx.viewHeap h (k.agree e)) off (i-(s.regs.rdi).toNat)
    else (bytes s.mem) i) = _
  have arena := k.arena
  have fact := StreamDropRx.viewAfter h (k.agree e) off
  have fact' := StreamDropRx.viewAfter h (k.launched.bank.view e.geometry) off
  split
  · rename_i hit
    rw [arena] at hit
    rw [if_pos hit,fact _ (by rw [arena];omega),fact' _ (by omega),arena]
  · rename_i hit
    rw [arena] at hit
    rw [if_neg hit]

end AtHeap

end Quic.StreamTell.X86_64

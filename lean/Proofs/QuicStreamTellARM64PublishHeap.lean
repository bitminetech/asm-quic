import Proofs.QuicStreamDropRxARM64CalleeFrame
import Proofs.QuicStreamTellARM64HeapRun
import Proofs.QuicStreamTellARM64HeapUnique
import Proofs.QuicHeapFreeARM64
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

variable {es : HeapLog}

theorem heapBack (e : Loaded l a) (act : Active a s (callOffset .releaseBlock)) :
    let u := invoke a.b .releaseBlock s
    AtHeap a m slots off u → HeapDone a m slots h off u t es →
      Active a t (callOffset .releaseBlock + 4) := by
  intro u k done
  have pc := done.witness.1.2.2
  have link : resume a.b .releaseBlock = continuation (a.calls (heapSite os.profile)) := resume_eq e _
  rw [← link] at pc
  exact ⟨done.frame,pc,done.sp.trans act.sp,
    (done.regs 27 (by decide)).trans act.arena,(done.regs 28 (by decide)).trans act.actions,
    (done.regs 20 (by decide)).trans act.stream,(done.regs 19 (by decide)).trans act.connection,
    (done.regs 26 (by decide)).trans act.freed,done.live,done.ambient.trans act.vectors,
    (done.regs 18 (by decide)).trans act.platform⟩

def freeSlots (a : Invocation os) (off : Nat) :=
  (releaseSlot os.profile,BitVec.ofNat 64 off)::staged a

def heapLog (a : Invocation os) (rest : Children Arm64.State) (es : HeapLog) :
    List (Observation (heapChildren a rest).Log) :=
  [.step (callEvent a.b .releaseBlock),.nested .heapFree (.inl es)]

theorem publishHeap (e : Loaded l a) (z : HeapImage a) (rest : Children Arm64.State)
    (act : Active a s (callOffset .releaseBlock))
    (bank : Installed os.profile a.b m (bytes s.mem) (freeSlots a off))
    (arena : reg s 0 = a.b.arena)
    (arg : reg s 1 = cell os.profile a.b (releaseSlot os.profile))
    (small : off < 2^64) (pick : allocatedBlock h off = some block) :
    ∃ es t, Route engine os.profile a.b (heapChildren a rest) (heapLog a rest es) s t ∧
      Active a t (callOffset .releaseBlock + 4) ∧
      Installed os.profile a.b (freedMemory a.b h off) (bytes t.mem) (staged a) ∧
      HeapSeen (Quic.HeapFree.ARM64.registered (heapOS os)) (heapKey os.profile a.b a.calls h off) es ∧ es.length ≤ 2400 := by
  obtain ⟨path,launched⟩ := launch .releaseBlock e act bank
  let u := invoke a.b .releaseBlock s
  have k : AtHeap a m (freeSlots a off) off u :=
    ⟨launched,arena,arg,List.mem_cons_self,small⟩
  obtain ⟨es,t,run,done⟩ := k.run e z pick rest
  exact ⟨es,t,(Route.block path (callScope e .releaseBlock)).append run,heapBack e act k done,
    done.bank.forget (fun _ hit => List.mem_cons_of_mem _ hit),done.seen,done.bound⟩

end Quic.StreamTell.ARM64

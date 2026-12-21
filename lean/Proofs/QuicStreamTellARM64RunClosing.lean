import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64Concluded
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

variable {other : Invocation os} {log log' : Registered.Trace}

theorem runClosing (e : Loaded l a) (z : Images a inner deps)
    (act : Active a s (afterLate .ack))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) (live : state.freed = false) :
    ∃ log t dst, Concluded a inner deps initial m start q state tx top s log t dst := by
  obtain ⟨cr,u,path,seen,ready,next⟩ :=
    runFinish e z.credit (releaseChildren a deps (noChild Arm64.State)) act bank ok
  have first := mountCredit (inner := inner) path
  have effect := finishEffect e.geometry m q state
  have masked : willRelease q.mask state.mask = willRelease q state := rfl
  have eq : creditTrace a deps q.mask state.mask cr = creditTrace a deps q state cr := rfl
  by_cases done : willRelease q state = true
  · rw [if_pos done] at next
    obtain ⟨t,dst,last,bound,result,list,abi,status,flag⟩ :=
      runRelease e z.release (noChild Arm64.State) next.1 next.2 ready
    rw [queueBefore] at last bound result
    have run := first.append (mountRelease (inner := inner) last)
    refine ⟨_,t,dst,run,?_,?_,?_,?_,abi,status,?_⟩
    · rw [Closing,if_pos done]
      exact ⟨_,effect,result⟩
    · refine ⟨cr,creditMasked seen,?_⟩
      rw [masked,if_pos done,eq]
      change _ = _ ++ releaseTrace _ _ (destructorTrace (releaseKey _ _ _ _ _ (state.queue.map Segment.mask) _))
      rw [maskReleaseKey];rfl
    · apply closingCost (a := a) (q := q) (state := state) (deps := deps) (top := top)
      · exact ⟨cr,seen,by rw [if_pos done];rfl⟩
      · exact fun _ => bound
    · rw [finishResult,if_pos done];exact list
    · rw [finishResult,if_pos done];exact flag
  · rw [if_neg done] at next
    obtain ⟨abi,status,out⟩ := next
    refine ⟨_,u,finishBytes a.b m q state,first,?_,?_,?_,?_,abi,status,?_⟩
    · rw [Closing,if_neg done];exact effect
    · exact ⟨cr,creditMasked seen,by rw [masked,if_neg done,List.append_nil,eq]⟩
    · exact Nat.le_trans (creditTraceCost seen deps) (by omega)
    · rw [finishResult,if_neg done];exact ready.list
    · rw [finishResult,if_neg done,liveBefore,live];exact out.flagged

end Quic.StreamTell.ARM64

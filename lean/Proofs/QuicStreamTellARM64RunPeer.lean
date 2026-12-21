import Proofs.QuicStreamTellARM64PeerMark
import Proofs.QuicStreamTellARM64PeerStore
import Proofs.QuicStreamTellARM64PeerCheck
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

def replenishLog (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :=
  peerBumpLog b ++ peerCapLog b ++ peerCheckLog b ++
    (if state.peerMax < peerLimit q state then peerStoreLog b ++ peerMarkLog b else [])

theorem peerBound (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :
    (replenishLog b q state).length ≤ 19 := by
  unfold replenishLog
  repeat' first | split | simp [peerBumpLog,peerCapLog,peerCheckLog,peerStoreLog,peerMarkLog]

theorem peerMasked (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :
    replenishLog b q.mask state.mask = replenishLog b q state := rfl

theorem runPeer (e : Loaded l a)
    (act : Active a s peerPC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : ReleaseReady a.b initial m start q state tx top)
    (small : q.maxStreams ≤ 2^60) (old : state.peerDone ≤ 2^60) (cap : state.peerMax ≤ 2^60) :
    ∃ t, Path engine os.profile a.b (replenishLog a.b q state) s t ∧
      Scoped os.profile a.b (replenishLog a.b q state) ∧ Active a t releasePC ∧
      Installed os.profile a.b (peerBytes a.b m q state) (bytes t.mem) (staged a) ∧
      ReleaseReady a.b initial (peerBytes a.b m q state) start q (replenish q state) tx top := by
  have g := e.geometry
  obtain ⟨u,bump,first,stored,count⟩ := peerBump e act bank ok.fields
  have done := ok.bump g
  obtain ⟨v,pick,third,afterAdd,val⟩ := peerCap (state := state) (q := q) e first stored done.fields.limit count small old
  obtain ⟨w,check,fourth,bk,kept⟩ := peerCheck (state := state) (q := q) e third afterAdd done.fields.peerMax cap val
  have path := (bump.append pick).append check
  have scope := ((peerBumpScope e).append (peerCapScope e)).append (peerCheckScope e)
  rw [replenishLog,peerBytes]
  by_cases h : state.peerMax < peerLimit q state
  · rw [if_pos h] at fourth
    rw [if_pos h,if_pos h]
    obtain ⟨y,store,last,bs⟩ := peerStore e fourth bk kept
    have update := done.fields.storePeerMax g (peerLimit q state)
    obtain ⟨t,mark,next,result⟩ := peerMark e last bs update
    exact ⟨t,path.append (store.append mark),scope.append ((peerStoreScope e).append (peerMarkScope e)),
      next,result,done.raise g h⟩
  · rw [if_neg h] at fourth
    rw [if_neg h,if_neg h,List.append_nil]
    have eq : replenish q state = incremented state := by
      unfold peerLimit at h
      simp only [replenish,if_neg h]
      rfl
    rw [eq]
    exact ⟨w,path,scope,fourth,bk,done⟩

end Quic.StreamTell.ARM64

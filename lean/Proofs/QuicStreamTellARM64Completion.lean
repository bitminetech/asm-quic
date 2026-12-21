import Proofs.QuicStreamTellARM64DoneTx
import Proofs.QuicStreamTellARM64DoneRx
import Proofs.QuicStreamTellARM64DoneTell
import Proofs.QuicStreamTellARM64DoneMask
import Proofs.QuicStreamTellARM64LocalFlag
import Proofs.QuicStreamTellARM64CreditSetup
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

def releasePC := 1036
def peerPC := 976

def completionLog (b : Buffers) (w : Address) :=
  if w &&& 64 = 0 then doneTxLog b
  else if w &&& 256 = 0 then doneTxLog b ++ doneRxLog b
  else if w &&& 24576 = 0 then doneTxLog b ++ doneRxLog b ++ doneTellLog b
  else if w &&& 1544 = 0 then doneTxLog b ++ doneRxLog b ++ doneTellLog b ++ doneMaskLog b ++ localFlagLog b
  else doneTxLog b ++ doneRxLog b ++ doneTellLog b ++ doneMaskLog b

theorem completionBound (b : Buffers) (w : Address) : (completionLog b w).length ≤ 16 := by
  unfold completionLog
  repeat' first | split | simp [doneTxLog,doneRxLog,doneTellLog,doneMaskLog,localFlagLog]

theorem completion (e : Loaded l a)
    (act : Active a s (callOffset .credit + 4))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine os.profile a.b (completionLog a.b (flags state)) s t ∧
      Scoped os.profile a.b (completionLog a.b (flags state)) ∧
      Active a t (if complete (flags state) then
        (if flags state &&& 1 = 0 then peerPC else releasePC) else 1064) ∧
      Installed os.profile a.b m (bytes t.mem) (staged a) := by
  have src : wordAt (bytes s.mem) (a.b.stream+48) = flags state :=
    (bank.streamField e.geometry (d := 48) (by decide)).trans view.flag
  simp only [completionLog,complete,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  obtain ⟨u0,r0path,m0,a0,h0⟩ := doneTx e act src
  have r0scope := doneTxScope e
  by_cases e0 : flags state &&& 64 = 0
  · rw [if_pos e0] at a0
    rw [if_pos e0,if_neg (fun h => h.1.1.1 e0)]
    exact ⟨u0,r0path,r0scope,a0,by rw [m0];exact bank⟩
  rw [if_neg e0] at a0
  rw [if_neg e0]
  obtain ⟨u1,r1path,m1,a1,h1⟩ := doneRx e a0 h0
  have r1scope := doneRxScope e
  by_cases e1 : flags state &&& 256 = 0
  · rw [if_pos e1] at a1
    rw [if_pos e1,if_neg (fun h => h.1.1.2 e1)]
    exact ⟨u1,(r0path.append r1path),(r0scope.append r1scope),a1,by rw [m1,m0];exact bank⟩
  rw [if_neg e1] at a1
  rw [if_neg e1]
  obtain ⟨u2,r2path,m2,a2,h2⟩ := doneTell e a1 h1
  have r2scope := doneTellScope e
  by_cases e2 : flags state &&& 24576 = 0
  · rw [if_pos e2] at a2
    rw [if_pos e2,if_neg (fun h => h.1.2 e2)]
    exact ⟨u2,((r0path.append r1path).append r2path),((r0scope.append r1scope).append r2scope),a2,by rw [m2,m1,m0];exact bank⟩
  rw [if_neg e2] at a2
  rw [if_neg e2]
  obtain ⟨u3,r3path,m3,a3,h3⟩ := doneMask e a2 h2
  have r3scope := doneMaskScope e
  by_cases e3 : flags state &&& 1544 = 0
  case neg =>
    rw [if_neg e3] at a3
    rw [if_neg e3,if_neg (fun h => e3 h.2)]
    exact ⟨u3,(((r0path.append r1path).append r2path).append r3path),(((r0scope.append r1scope).append r2scope).append r3scope),a3,by rw [m3,m2,m1,m0];exact bank⟩
  rw [if_pos e3] at a3
  rw [if_pos e3,if_pos ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩]
  obtain ⟨u4,r4path,m4,a4,h4⟩ := localFlag e a3 h3
  have r4scope := localFlagScope e
  exact ⟨u4,((((r0path.append r1path).append r2path).append r3path).append r4path),((((r0scope.append r1scope).append r2scope).append r3scope).append r4scope),a4,by rw [m4,m3,m2,m1,m0];exact bank⟩

end Quic.StreamTell.ARM64

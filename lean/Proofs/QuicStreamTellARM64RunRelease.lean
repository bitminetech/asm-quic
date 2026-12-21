import Proofs.QuicStreamTellARM64Finish
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64ReleaseExit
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

theorem releasedBack (e : Loaded l a) (act : Active a s (callOffset .release)) :
    let u := invoke a.b .release s
    AtRelease a m slots u → Released a deps m slots tx xs u t → AtOne a t := by
  intro u k done
  have pc := done.pc
  have link : resume a.b .release = continuation (a.calls (releaseSite os.profile)) := resume_eq e _
  rw [← link] at pc
  exact ⟨done.frame,pc,done.sp.trans act.sp,done.live,done.ambient.trans act.vectors,
    (done.regs 18 (by decide)).trans act.platform,(done.regs 26 (by decide)).trans act.freed⟩

def retirementLog (a : Invocation os) (deps : Dependencies os.profile) (rest : Children Arm64.State) (es : ReleaseLog) :
    List (Observation (releaseChildren a deps rest).Log) :=
  (destructSetupLog os.profile a.b).map Observation.step ++
    ([.step (callEvent a.b .release)] ++
      ([.nested .release (.inl es)] ++ (finishOneLog os.profile a.b).map Observation.step))

theorem runRelease (e : Loaded l a) (z : ReleaseImage a deps) (rest : Children Arm64.State)
    (act : Active a s releasePC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : ReleaseReady a.b initial m start q state tx top) :
    let es := destructorTrace (releaseKey os.profile a.b a.calls deps tx state.queue top)
    ∃ t dst, Route engine os.profile a.b (releaseChildren a deps rest) (retirementLog a deps rest es) s t ∧
      es.length ≤ destructorBudget a.b tx state.queue ∧
      Retired a.b (localBytes a.b m) (localBytes a.b dst) tx state.queue ∧
      PublishedList a.b initial dst start q {state with freed := true} ∧
      restores a t ∧ reg t 0 = 0 ∧ Flagged os.profile a.b dst (bytes t.mem) true := by
  intro es
  obtain ⟨v,setup,next,stored,arena,arg⟩ := setupDestructor e act bank
  obtain ⟨path,launched⟩ := launch .release e next stored
  let u := invoke a.b .release v
  have k : AtRelease a m (staged a) u :=
    ⟨launched,arena,arg⟩
  obtain ⟨w,run,bound,done⟩ := k.run e z ok rest
  have ready := releasedBack e next k done
  obtain ⟨t,last,abi,status,out⟩ := throughOne e (releaseChildren a deps rest) ready done.bank
  exact ⟨t,_,(Route.block setup (destructSetupScope e)).append
    ((Route.block path (callScope e .release)).append (run.append last)),bound,done.result,
    ok.list.retired e.geometry _,abi,status,out⟩

end Quic.StreamTell.ARM64

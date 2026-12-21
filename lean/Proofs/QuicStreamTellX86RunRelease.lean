import Proofs.QuicStreamTellX86Finish
import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86ReleaseExit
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

theorem releasedBack (e : Loaded l a) (act : CanRelease a s (callOffset .release)) :
    let u := invoke a.b .release s
    AtRelease a m slots u → Released a deps m slots tx xs u t → AtOne a t := by
  intro u k done
  have pc := done.pc
  have link : resume a.b .release = continuation (a.calls (releaseSite os.profile)) := resume_eq e _
  rw [← link] at pc
  have sp : t.regs.rsp = a.b.fp os.profile := by
    rw [done.sp,k.launched.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  exact ⟨done.frame,pc,sp,done.live,done.ambient.trans act.ambient⟩

def retirementLog (a : Invocation os) (deps : Dependencies os.profile) (rest : Children Cpu) (es : ReleaseLog) :
    List (Observation (releaseChildren a deps rest).Log) :=
  (destructSetupLog os.profile a.b).map Observation.step ++
    ([.step (callEvent os.profile a.b .release)] ++
      ([.nested .release (.inl es)] ++ (finishOneLog os.profile a.b).map Observation.step))

theorem runRelease (e : Loaded l a) (z : ReleaseImage a deps) (rest : Children Cpu)
    (act : Active a s releasePC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : ReleaseReady a.b initial m start q state tx top) :
    let es := destructorTrace (releaseKey os.profile a.b a.calls deps tx state.queue top)
    ∃ t dst, Route engine os.profile a.b (releaseChildren a deps rest) (retirementLog a deps rest es) s t ∧
      es.length ≤ destructorBudget a.b tx state.queue ∧
      Retired a.b (localBytes a.b m) (localBytes a.b dst) tx state.queue ∧
      PublishedList a.b initial dst start q {state with freed := true} ∧
      restores a t ∧ t.regs.rax = 0 ∧ Flagged os.profile a.b dst (bytes t.mem) true := by
  intro es
  obtain ⟨v,setup,next,stored,arena,arg⟩ := setupDestructor e act bank
  have dest : canonical (a.b.child .release) = true := by
    apply (z.executable _ List.mem_cons_self _ _).2
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> change 0 < 296 <;> decide)⟩
  obtain ⟨path,launched⟩ := launchRelease .release e next stored dest
  let u := invoke a.b .release v
  have k : AtRelease a m (staged a) u :=
    ⟨launched,arena,arg⟩
  obtain ⟨w,run,bound,done⟩ := k.run e z ok rest
  have ready := releasedBack e next k done
  obtain ⟨t,last,abi,status,out⟩ := throughOne e (releaseChildren a deps rest) ready done.bank
  exact ⟨t,_,(Route.block setup (destructSetupScope e)).append
    ((Route.block path (callScope e .release)).append (run.append last)),bound,done.result,
    ok.list.retired e.geometry _,abi,status,out⟩

end Quic.StreamTell.X86_64

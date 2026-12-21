import Proofs.QuicStreamTellReleaseReady
import Proofs.QuicStreamTellARM64RunNotices
import Proofs.QuicStreamTellARM64CreditSites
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

def creditSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+924,4,[]⟩,
   ⟨b.entry+928,4,[]⟩,
   ⟨b.entry+932,4,[]⟩]

theorem creditSetupScope (e : Loaded l a) : Scoped os.profile a.b (creditSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 924)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 928)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 932)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupCredit (e : Loaded l a) (act : Active a s (afterLate .ack)) :
    ∃ t, Path engine os.profile a.b (creditSetupLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧ Active a t (callOffset .credit) ∧
      reg t 0 = a.b.arena+16 ∧
      reg t 1 = a.b.connection ∧
      reg t 2 = a.b.stream := by
  let u0 := s
  have p0 : u0.pc = a.b.entry+924 := act.pc
  have r0 := at_inst924 (s := u0) e act.frame act.live p0
  let u1 := inst924 u0
  change Path engine os.profile a.b [⟨a.b.entry+924,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+928 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst928 (s := u1) e act.frame act.live p1
  let u2 := inst928 u1
  change Path engine os.profile a.b [⟨a.b.entry+928,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+932 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst932 (s := u2) e act.frame act.live p2
  let u3 := inst932 u2
  change Path engine os.profile a.b [⟨a.b.entry+932,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+936 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨u3,r0.append (r1.append r2),rfl,
    ⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    congrArg (fun v : Address => v+16) act.arena,act.connection,act.stream⟩

def updateLog (a : Invocation os) (rest : Children Arm64.State) (log : CreditLog) :=
  (creditSetupLog a.b).map Observation.step ++ creditLog a rest log

theorem runCredit (e : Loaded l a) (z : CreditImage a) (rest : Children Arm64.State)
    (act : Active a s (afterLate .ack))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) :
    ∃ log t, Route engine os.profile a.b (creditChildren a rest) (updateLog a rest log) s t ∧
      Active a t (callOffset .credit + 4) ∧
      Installed os.profile a.b (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        (bytes t.mem) (staged a) ∧
      ReleaseReady a.b initial (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        start q (credited q state) tx top ∧ CreditSeen a q state log := by
  obtain ⟨u,path,same,next,cfg,conn,str⟩ := setupCredit e act
  rw [← same] at bank
  obtain ⟨log,t,run,live,stored,seen⟩ := publishCredit e z rest next bank cfg conn str ok.fields ok.valid.credit
  exact ⟨log,t,(Route.block path (creditSetupScope e)).append run,live,stored,ok.credited e.geometry,seen⟩

end Quic.StreamTell.ARM64

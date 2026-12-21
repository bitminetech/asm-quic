import Proofs.QuicStreamTellReleaseReady
import Proofs.QuicStreamTellX86RunNotices
import Proofs.QuicStreamTellX86CreditSites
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

def creditSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+966,4,[]⟩,
   ⟨b.entry+970,3,[]⟩,
   ⟨b.entry+973,3,[]⟩]

theorem creditSetupScope (e : Loaded l a) : Scoped os.profile a.b (creditSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 966)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 970)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 973)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupCredit (e : Loaded l a) (act : Active a s (afterLate .ack)) :
    ∃ t, Path engine os.profile a.b (creditSetupLog a.b) s t ∧
      (bytes t.mem) = (bytes s.mem) ∧ Active a t (callOffset .credit) ∧
      t.regs.rdi = a.b.arena+16 ∧
      t.regs.rsi = a.b.connection ∧
      t.regs.rdx = a.b.stream := by
  let u0 := s
  have p0 : u0.rip = a.b.entry+966 := act.pc
  have r0 := at_inst966 (s := u0) e act.frame act.live p0
  let u1 := inst966 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+970 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst970 (s := u1) e act.frame act.live p1
  let u2 := inst970 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+973 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst973 (s := u2) e act.frame act.live p2
  let u3 := inst973 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+976 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨u3,r0.append (r1.append r2),rfl,
    ⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    congrArg (fun v : Address => v+16) act.arena,act.connection,act.stream⟩

def updateLog (a : Invocation os) (rest : Children Cpu) (log : CreditLog) :=
  (creditSetupLog a.b).map Observation.step ++ creditLog a rest log

theorem runCredit (e : Loaded l a) (z : CreditImage a) (rest : Children Cpu)
    (act : Active a s (afterLate .ack))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) :
    ∃ log t, Route engine os.profile a.b (creditChildren a rest) (updateLog a rest log) s t ∧
      Active a t (callOffset .credit + 5) ∧
      Installed os.profile a.b (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        (bytes t.mem) (staged a) ∧
      ReleaseReady a.b initial (creditBytes a.b m (Quic.StreamCredit.reference q.windows state.credit))
        start q (credited q state) tx top ∧ CreditSeen a q state log := by
  obtain ⟨u,path,same,next,cfg,conn,str⟩ := setupCredit e act
  rw [← same] at bank
  obtain ⟨log,t,run,live,stored,seen⟩ := publishCredit e z rest next bank cfg conn str ok.fields ok.valid.credit
  exact ⟨log,t,(Route.block path (creditSetupScope e)).append run,live,stored,ok.credited e.geometry,seen⟩

end Quic.StreamTell.X86_64

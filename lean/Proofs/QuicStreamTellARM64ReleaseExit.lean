import Proofs.QuicStreamTellFlagged
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64ReleaseSetup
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

def oneLog (b : Buffers) : List Event :=
  [⟨b.entry+1056,4,[]⟩,
   ⟨b.entry+1060,4,[]⟩]

theorem oneScope (e : Loaded l a) : Scoped os.profile a.b (oneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1056)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1060)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure AtOne (a : Invocation os) (s : Arm64.State) : Prop where
  frame : Framed a s
  pc : s.pc = a.b.entry+1056
  sp : s.sp = a.b.fp os.profile
  live : s.status = .Running
  vectors : s.vregs = a.initial.vregs
  platform : reg s 18 = reg a.initial 18
  freed : reg s 26 = a.b.freed

def finishOneLog (p : Profile) (b : Buffers) :=
  oneLog b ++ (publishLog p b ++ restoreLog p b)

theorem throughOne (e : Loaded l a) (c : Children Arm64.State)
    (act : AtOne a s) (bank : Installed os.profile a.b m (bytes s.mem) (staged a)) :
    ∃ t, Route engine os.profile a.b c ((finishOneLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Flagged os.profile a.b m (bytes t.mem) true := by
  have p0 := act.pc
  have r0 := at_inst1056 (s := s) e act.frame act.live p0
  let u := inst1056 s
  change Path engine os.profile a.b [⟨a.b.entry+1056,4,[]⟩] s u at r0
  have p1 : u.pc = a.b.entry+1060 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1060 (s := u) e act.frame act.live p1
  change Path engine os.profile a.b [⟨a.b.entry+1060,4,[]⟩] u (inst1060 u) at r1
  have both := r0.append r1
  have next : (inst1060 u).pc = a.b.entry+1068 := by
    change u.pc+8 = _
    rw [p1,BitVec.add_assoc];rfl
  have ready : AtReturn a (inst1060 u) 1 := by
    refine ⟨act.frame,act.live,next,act.sp,⟨act.vectors,act.platform⟩,act.freed,rfl,?_⟩
    exact ⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ mem)⟩
  obtain ⟨t,last,regs,code,out⟩ := throughReturn e ready c
  refine ⟨t,?_,regs,code,bank.one out⟩
  rw [finishOneLog,List.map_append]
  exact (Route.block both (oneScope e)).append last

end Quic.StreamTell.ARM64

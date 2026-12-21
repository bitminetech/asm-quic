import Proofs.QuicStreamTellFlagged
import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86ReleaseSetup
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

def oneLog (b : Buffers) : List Event :=
  [⟨b.entry+1118,5,[]⟩,
   ⟨b.entry+1123,2,[]⟩]

theorem oneScope (e : Loaded l a) : Scoped os.profile a.b (oneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1118)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1123)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure AtOne (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  pc : s.rip = a.b.entry+1118
  sp : s.regs.rsp = a.b.fp os.profile
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

def finishOneLog (p : Profile) (b : Buffers) :=
  oneLog b ++ (publishLog p b ++ restoreLog p b)

theorem throughOne (e : Loaded l a) (c : Children Cpu)
    (act : AtOne a s) (bank : Installed os.profile a.b m (bytes s.mem) (staged a)) :
    ∃ t, Route engine os.profile a.b c ((finishOneLog os.profile a.b).map Observation.step) s t ∧
      restores a t ∧ t.regs.rax = 0 ∧ Flagged os.profile a.b m (bytes t.mem) true := by
  have p0 := act.pc
  have r0 := at_inst1118 (s := s) e act.frame act.live p0
  let u := inst1118 s
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1123 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1123 (s := u) e act.frame act.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1123 u) at r1
  have canon : canonical (a.b.entry+1127) = true :=
    (e.executable _ (e.geometry.site (d := 1127) (by rw [size os];decide))).2
  have addr : u.rip+2+2 = a.b.entry+1127 := by rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst1123,addr,Cpu.setRipChecked,if_pos canon,p1] at r1
  have both := r0.append r1
  have ready : AtReturn a {u with rip := a.b.entry+1127} 1 := by
    refine ⟨act.frame,act.live,rfl,act.sp,act.ambient,bank.value 0 _ (by simp [staged]),rfl,?_⟩
    exact ⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))⟩
  obtain ⟨t,last,regs,code,out⟩ := throughReturn e ready c
  refine ⟨t,?_,regs,code,bank.one out⟩
  rw [finishOneLog,List.map_append]
  exact (Route.block both (oneScope e)).append last

end Quic.StreamTell.X86_64

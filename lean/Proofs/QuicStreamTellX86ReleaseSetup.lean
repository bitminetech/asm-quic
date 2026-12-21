import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86ReleaseSites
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

structure CanRelease (a : Invocation os) (s : Cpu) (i : Nat) : Prop where
  frame : Framed a s
  pc : s.rip = a.b.entry + BitVec.ofNat 64 i
  sp : s.regs.rsp = a.b.fp os.profile
  live : s.ms = none
  direction : s.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

theorem launchRelease (j : Call) (e : Loaded l a) (act : CanRelease a s (callOffset j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (dest : canonical (a.b.child j.kind) = true) :
    let t := invoke a.b j s
    Path engine os.profile a.b [callEvent os.profile a.b j] s t ∧ Launched a m slots j t := by
  intro t
  have path := invokePath j e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b j) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b j := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨path,frame,bank.below hit low mem,rfl,sp,ret,act.live,act.direction⟩

def destructSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1097,3,[]⟩,
   ⟨b.entry+1100,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+1105,5,[]⟩,
   ⟨b.entry+1110,3,[]⟩]

theorem destructSetupScope (e : Loaded l a) : Scoped os.profile a.b (destructSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1097)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1100)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 1105)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1110)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupDestructor (e : Loaded l a) (act : Active a s 1097)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a)) :
    ∃ t, Path engine os.profile a.b (destructSetupLog os.profile a.b) s t ∧
      CanRelease a t (callOffset .release) ∧
      Installed os.profile a.b m (bytes t.mem) (releaseSlots os.profile a.b (staged a)) ∧
      t.regs.rdi = a.b.arena ∧
      t.regs.rsi = cell os.profile a.b (sharedOffset os.profile) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+1097 := act.pc
  have r0 := at_inst1097 (s := u0) e act.frame act.live p0
  let u1 := inst1097 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+1100 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have delta : u1.regs.rsp+32 = cell os.profile a.b 32 := by rw [show u1.regs.rsp = _ from act.sp];rfl
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have value : u1.regs.rbp = BitVec.ofNat 64 a.b.layout.stream := by
    change s.regs.rbp-s.regs.r15 = _
    rw [act.stream,act.arena,Buffers.stream];bv_omega
  have r1 := at_inst1100 (s := u1) e act.frame act.live p1
  let u2 := inst1100 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+32,8)]⟩] u1 u2 at r1
  rw [p1,delta] at r1
  have p2 : u2.rip = a.b.entry+1105 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,push⟩ := store_at e act.frame (t := u2) (w := BitVec.ofNat 64 a.b.layout.stream) wr
    (by rw [← delta,← value];rfl)
  have ready := bank.push g (i := 32) (by cases os <;> decide) (by decide)
    (by cases os <;> simp [staged,initialSlots,saved] <;> decide) push
  have r2 := at_inst1105 (s := u2) e frame act.live p2
  let u3 := inst1105 u2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+1110 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1110 (s := u3) e frame act.live p3
  let u4 := inst1110 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+1113 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have slot : sharedOffset os.profile = 32 := by cases os <;> rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨frame,p4,act.sp,
      act.live,act.direction,act.ambient⟩,
    ?_,act.arena,?_⟩
  · rw [releaseSlots,slot];exact ready
  · rw [slot];exact delta

end Quic.StreamTell.X86_64

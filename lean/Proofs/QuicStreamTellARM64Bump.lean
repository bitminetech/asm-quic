import Proofs.QuicStreamTellARM64CounterSites
import Proofs.QuicStreamTellCounters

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

def counterLog (b : Buffers) : List Event :=
  [⟨b.entry+408,4,[(.read,b.stream+312,8)]⟩,
   ⟨b.entry+412,4,[]⟩,
   ⟨b.entry+416,4,[(.write,b.stream+312,8)]⟩,
   ⟨b.entry+420,4,[(.read,b.connection+2144,8)]⟩,
   ⟨b.entry+424,4,[]⟩,
   ⟨b.entry+428,4,[(.write,b.connection+2144,8)]⟩]

theorem counterScope (e : Loaded l a) : Scoped os.profile a.b (counterLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+312,8)) (show reads os.profile a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+312,8)) (show writes os.profile a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2144,8)) (show reads os.profile a.b (a.b.connection+2144) 8 from .inl (g.connRead (d := 2144) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2144,8)) (show writes os.profile a.b (a.b.connection+2144) 8 from .inl (g.connRead (d := 2144) (by decide) (by decide))))) ?_
  exact .empty

variable {u v ptr off : Address}
open Quic.StreamFree.Registered (written)

def Amount (t : Arm64.State) (n : Nat) := Selected t n

private theorem bumpConnection (e : Loaded l a) (act : Active a s 420)
    (bank : Installed os.profile a.b m (bytes s.mem) (copySlots a n))
    (head : HeadReg s off) (base : BlockReg s ptr) (selected : Selected s n)
    (consumed : wordAt m (a.b.connection+2144) = v) :
    ∃ t, Path engine os.profile a.b ((counterLog a.b).drop 3) s t ∧
      Active a t 432 ∧
      Installed os.profile a.b (written m (a.b.connection+2144) (v+BitVec.ofNat 64 n))
        (bytes t.mem) (copySlots a n) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Amount t n := by
  have g := e.geometry
  have cd := g.connRead (d := 2144) (n := 8) (by decide) (by decide)
  have frame := act.frame
  have p3 : s.pc = a.b.entry+420 := act.pc
  have conn := act.connection
  have val1 : s.mem.read64 (reg s 19+2144) = v := by
    rw [conn,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.connection+2144).toNat+8 ≤ 2^64 from subvalid g.state cd)]
    exact (sameWord g.state cd (bank.state g)).trans consumed
  have r3 := at_inst420 (s := s) e frame act.live p3 (show s.mem.canRead (reg s 19+2144) 8 = true from frame.read e _ _ (by rw [conn];exact .inl cd))
  let u4 := inst420 s
  change Path engine os.profile a.b [⟨a.b.entry+420,4,[(.read,reg s 19+2144,8)]⟩] s u4 at r3
  rw [conn] at r3
  have p4 : u4.pc = a.b.entry+424 := by
    change s.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst424 (s := u4) e frame act.live p4
  let u5 := inst424 u4
  change Path engine os.profile a.b [⟨a.b.entry+424,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+428 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst428 (s := u5) e frame act.live p5 (show s.mem.canWrite (reg s 19+2144) 8 = true from frame.write e _ _ (by rw [conn];exact .inl cd))
  let u6 := inst428 u5
  change Path engine os.profile a.b [⟨a.b.entry+428,4,[(.write,reg s 19+2144,8)]⟩] u5 u6 at r5
  rw [conn] at r5
  have p6 : u6.pc = a.b.entry+432 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  obtain ⟨done,store1⟩ := store_at e frame (t := u6) (x := a.b.connection+2144)
    (w := v+BitVec.ofNat 64 n) (.inl cd) (by rw [← conn,← val1,← (show reg s 24 = _ from selected)];rfl)
  have result := bank.writeState g cd store1
  exact ⟨u6,r3.append (r4.append r5),
    ⟨done,p6,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    result,head,base,selected⟩

theorem bump (e : Loaded l a) (act : Active a s (callOffset .moveData + 4))
    (bank : Installed os.profile a.b m (bytes s.mem) (copySlots a n))
    (head : HeadReg s off) (base : BlockReg s ptr) (selected : Selected s n)
    (cursor : wordAt m (a.b.stream+312) = u)
    (consumed : wordAt m (a.b.connection+2144) = v) :
    ∃ t, Path engine os.profile a.b (counterLog a.b) s t ∧
      Active a t 432 ∧
      Installed os.profile a.b (counters a.b m u v n) (bytes t.mem) (copySlots a n) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Amount t n := by
  have g := e.geometry
  have rd := g.streamRead (d := 312) (n := 8) (by decide) (by decide)
  have word := (sameWord g.state rd (bank.state g)).trans cursor
  let u0 := s
  have p0 : s.pc = a.b.entry+408 := act.pc
  have stream := act.stream
  have val0 : u0.mem.read64 (reg s 20+312) = u := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+312).toNat+8 ≤ 2^64 from subvalid g.state rd)]
    exact word
  have r0 := at_inst408 (s := u0) e act.frame act.live p0 (show u0.mem.canRead (reg s 20+312) 8 = true from act.frame.read e _ _ (by rw [stream];exact .inl rd))
  let u1 := inst408 u0
  change Path engine os.profile a.b [⟨a.b.entry+408,4,[(.read,reg s 20+312,8)]⟩] u0 u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+412 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst412 (s := u1) e act.frame act.live p1
  let u2 := inst412 u1
  change Path engine os.profile a.b [⟨a.b.entry+412,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+416 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst416 (s := u2) e act.frame act.live p2 (show u0.mem.canWrite (reg s 20+312) 8 = true from act.frame.write e _ _ (by rw [stream];exact .inl rd))
  let u3 := inst416 u2
  change Path engine os.profile a.b [⟨a.b.entry+416,4,[(.write,reg s 20+312,8)]⟩] u2 u3 at r2
  rw [stream] at r2
  have p3 : u3.pc = a.b.entry+420 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store0⟩ := store_at e act.frame (t := u3) (x := a.b.stream+312)
    (w := u+BitVec.ofNat 64 n) (.inl rd) (by rw [← stream,← val0,← (show reg s 24 = _ from selected)];rfl)
  have after := bank.writeState g rd store0
  have step : Active a u3 420 :=
    ⟨frame,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩
  obtain ⟨t,path,done,result,h,b,amt⟩ := bumpConnection e step after head base selected
    ((connAfterCursor g _).trans consumed)
  exact ⟨t,r0.append (r1.append (r2.append path)),done,result,h,b,amt⟩

end Quic.StreamTell.ARM64

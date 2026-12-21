import Proofs.QuicStreamTellOpenMemory
import Proofs.QuicStreamTellARM64OpenEndSites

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

variable {kind : Address} {count n : Nat}

variable {inner : Load os.profile} {mode : OpenMode}

variable {q : Request} {f : Address}

def finishOpenLog (b : Buffers) (count : Nat) : List Event :=
  [⟨b.entry+208,4,[(.read,b.stream+40,8)]⟩,
   ⟨b.entry+212,4,[(.write,actionRecord b count+32,8)]⟩,
   ⟨b.entry+216,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+220,4,[]⟩,
   ⟨b.entry+224,4,[(.write,b.stream+48,8)]⟩]

theorem finishOpenScope (e : Loaded l a) (fields : OpenFields a.b m q count f) :
    Scoped os.profile a.b (finishOpenLog a.b count) := by
  have g := e.geometry
  have rd40 : reads os.profile a.b (a.b.stream+40) 8 := .inl (g.streamRead (d := 40) (by decide) (by decide))
  have rd48 : reads os.profile a.b (a.b.stream+48) 8 := .inl (g.streamRead (d := 48) (by decide) (by decide))
  have wr32 : writes os.profile a.b (actionRecord a.b count+32) 8 := .inr (.inl (fields.destination g).1)
  have wr48 : writes os.profile a.b (a.b.stream+48) 8 := .inl (g.streamRead (d := 48) (by decide) (by decide))
  refine Scoped.cons (g.observed (d := 208) (w := 4)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream+40,8)) rd40)) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,actionRecord a.b count+32,8)) wr32)) ?_
  refine Scoped.cons (g.observed (d := 216) (w := 4)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream+48,8)) rd48)) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 224) (w := 4)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.stream+48,8)) wr48)) ?_
  exact .empty

theorem clearOpen (e : Loaded l a) (act : Active a s 216)
    (taggedBank : Installed os.profile a.b (tagged a.b m q count) (bytes s.mem) slots)
    (value : Quic.StreamFree.Registered.wordAt (bytes s.mem) (a.b.stream+48) = f) :
    ∃ t, Path engine os.profile a.b ((finishOpenLog a.b count).drop 2) s t ∧
      Active a t 228 ∧ Installed os.profile a.b (opened a.b m q count f) (bytes t.mem) slots := by
  have g := e.geometry
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have stream : reg s 20 = a.b.stream := act.stream
  have frame := act.frame
  have p2 := act.pc
  have perm : s.mem.canWrite (reg s 20+48) 8 = true :=
    frame.write e _ _ (by rw [stream];exact .inl rd48)
  have flags : s.mem.read64 (reg s 20+48) = f := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact value
  let u3 := inst216 s
  have r2 := at_inst216 (s := s) e frame act.live p2
    (frame.read e _ _ (by rw [stream];exact .inl rd48))
  change Path engine os.profile a.b [⟨a.b.entry+216,4,[(.read,reg s 20+48,8)]⟩] s u3 at r2
  rw [stream] at r2
  have p3 : u3.pc = a.b.entry+220 := by
    change s.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst220 u3
  have r3 := at_inst220 (s := u3) e frame act.live p3
  change Path engine os.profile a.b [⟨a.b.entry+220,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+224 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst224 u4
  have r4 := at_inst224 (s := u4) e frame act.live p4
    perm
  change Path engine os.profile a.b [⟨a.b.entry+224,4,[(.write,reg s 20+48,8)]⟩] u4 u5 at r4
  rw [stream] at r4
  have p5 : u5.pc = a.b.entry+228 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨done,result⟩ := store_at e frame (t := u5) (x := a.b.stream+48) (w := f &&& ~~~2)
    (.inl rd48) (by rw [← stream,← flags];rfl)
  exact ⟨u5,r2.append (r3.append r4),
    ⟨done,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    taggedBank.writeState g rd48 result⟩

theorem finishOpen (e : Loaded l a) (act : Active a s (callOffset .openConn + 4))
    (ptr : RecordPointer .openConn s (actionRecord a.b count))
    (fields : OpenFields a.b m q count f)
    (bank : Installed os.profile a.b (handleFields a.b m q count) (bytes s.mem) slots) :
    ∃ t, Path engine os.profile a.b (finishOpenLog a.b count) s t ∧
      Active a t 228 ∧ Installed os.profile a.b (opened a.b m q count f) (bytes t.mem) slots := by
  have g := e.geometry
  have rd40 := g.streamRead (d := 40) (n := 8) (by decide) (by decide)
  have dst := (fields.destination g).1
  have stream : reg s 20 = a.b.stream := act.stream
  have record : reg s 21 = actionRecord a.b count := ptr
  have tag : s.mem.read64 (reg s 20+40) = q.tag := by
    rw [stream,Quic.TPWrite.ARM64.read_word _ _ (show (a.b.stream+40).toNat+8 ≤ 2^64 from subvalid g.state rd40)]
    exact fields.tagWord g bank
  have p0 : s.pc = a.b.entry+208 := act.pc
  have wr : s.mem.canWrite (reg s 21+32) 8 = true :=
    act.frame.write e _ _ (by rw [record];exact .inr (.inl dst))
  let u1 := inst208 s
  have r0 := at_inst208 (s := s) e act.frame act.live p0
    (act.frame.read e _ _ (by rw [stream];exact .inl rd40))
  change Path engine os.profile a.b [⟨a.b.entry+208,4,[(.read,reg s 20+40,8)]⟩] s u1 at r0
  rw [stream] at r0
  have p1 : u1.pc = a.b.entry+212 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst212 u1
  have r1 := at_inst212 (s := u1) e act.frame act.live p1
    wr
  change Path engine os.profile a.b [⟨a.b.entry+212,4,[(.write,reg s 21+32,8)]⟩] u1 u2 at r1
  rw [record] at r1
  have p2 : u2.pc = a.b.entry+216 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u2) (w := q.tag)
    (.inr (.inl dst)) (by rw [← record,← tag];rfl)
  have taggedBank := bank.writeList g dst mem
  have next : Active a u2 216 :=
    ⟨frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩
  obtain ⟨t,tail,done,result⟩ := clearOpen (q := q) (m := m) (count := count) e next taggedBank
    (fields.flagsWord g bank mem)
  exact ⟨t,r0.append (r1.append tail),done,result⟩

end Quic.StreamTell.ARM64

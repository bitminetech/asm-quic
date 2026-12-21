import Proofs.QuicStreamTellOpenMemory
import Proofs.QuicStreamTellX86OpenEndSites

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

variable {kind : Address} {count n : Nat}

variable {inner : Load os.profile} {mode : OpenMode}

variable {q : Request} {f : Address}

def finishOpenLog (b : Buffers) (count : Nat) : List Event :=
  [⟨b.entry+196,4,[(.read,b.stream+40,8)]⟩,
   ⟨b.entry+200,5,[(.write,actionRecord b count+32,8)]⟩,
   ⟨b.entry+205,5,[(.read,b.stream+48,8),(.write,b.stream+48,8)]⟩]

theorem finishOpenScope (e : Loaded l a) (fields : OpenFields a.b m q count f) :
    Scoped os.profile a.b (finishOpenLog a.b count) := by
  have g := e.geometry
  have rd40 : reads os.profile a.b (a.b.stream+40) 8 := .inl (g.streamRead (d := 40) (by decide) (by decide))
  have rd48 : reads os.profile a.b (a.b.stream+48) 8 := .inl (g.streamRead (d := 48) (by decide) (by decide))
  have wr32 : writes os.profile a.b (actionRecord a.b count+32) 8 := .inr (.inl (fields.destination g).1)
  have wr48 : writes os.profile a.b (a.b.stream+48) 8 := .inl (g.streamRead (d := 48) (by decide) (by decide))
  refine Scoped.cons (g.observed (d := 196) (w := 4)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.stream+40,8)) rd40)) ?_
  refine Scoped.cons (g.observed (d := 200) (w := 5)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,actionRecord a.b count+32,8)) wr32)) ?_
  refine Scoped.cons (g.observed (d := 205) (w := 5)
    (by rw [size os];decide) (by decide) ?_) .empty
  intro op h
  rcases List.mem_cons.mp h with rfl|h
  · exact rd48
  · cases List.mem_singleton.mp h;exact wr48

theorem finishOpen (e : Loaded l a) (act : Active a s (callOffset .openConn + 5))
    (ptr : RecordPointer .openConn s (actionRecord a.b count))
    (fields : OpenFields a.b m q count f)
    (bank : Installed os.profile a.b (handleFields a.b m q count) (bytes s.mem) slots) :
    ∃ t, Path engine os.profile a.b (finishOpenLog a.b count) s t ∧
      Active a t 210 ∧ Installed os.profile a.b (opened a.b m q count f) (bytes t.mem) slots := by
  have g := e.geometry
  have rd40 := g.streamRead (d := 40) (n := 8) (by decide) (by decide)
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have dst := (fields.destination g).1
  have stream : s.regs.rbp = a.b.stream := act.stream
  have record : s.regs.r12 = actionRecord a.b count := ptr
  have tag : s.mem.readSize .q (s.regs.rbp+40) = q.tag := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+40).toNat+8 ≤ 2^64 from subvalid g.state rd40)]
    exact fields.tagWord g bank
  have p0 : s.rip = a.b.entry+196 := act.pc
  let u1 := inst196 s
  have r0 := at_inst196 (s := s) e act.frame act.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+40,8)]⟩] s u1 at r0
  rw [p0,stream] at r0
  have p1 : u1.rip = a.b.entry+200 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst200 u1
  have r1 := at_inst200 (s := u1) e act.frame act.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.r12+32,8)]⟩] u1 u2 at r1
  rw [p1,record] at r1
  have p2 : u2.rip = a.b.entry+205 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u2) (w := q.tag)
    (.inr (.inl dst)) (by rw [← record,← tag];rfl)
  have taggedBank := bank.writeList g dst mem
  have flags : u2.mem.readSize .q (s.regs.rbp+48) = f := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+48).toNat+8 ≤ 2^64 from subvalid g.state rd48)]
    exact fields.flagsWord g bank mem
  let u3 := inst205 u2
  have r2 := at_inst205 (s := u2) e frame act.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rbp+48,8),(.write,s.regs.rbp+48,8)]⟩] u2 u3 at r2
  rw [p2,stream] at r2
  have p3 : u3.rip = a.b.entry+210 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨done,result⟩ := store_at e frame (t := u3) (x := a.b.stream+48) (w := f &&& ~~~2)
    (.inl rd48) (by rw [← stream,← flags];rfl)
  exact ⟨u3,r0.append (r1.append r2),
    ⟨done,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    taggedBank.writeState g rd48 result⟩

end Quic.StreamTell.X86_64

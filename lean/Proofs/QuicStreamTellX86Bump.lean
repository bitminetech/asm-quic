import Proofs.QuicStreamTellX86CounterSites
import Proofs.QuicStreamTellCounters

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

def counterLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+425,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+430,7,[(.read,b.stream+312,8),(.write,b.stream+312,8)]⟩,
   ⟨b.entry+437,7,[(.read,b.connection+2144,8),(.write,b.connection+2144,8)]⟩]

theorem counterScope (e : Loaded l a) : Scoped os.profile a.b (counterLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 425)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (show reads os.profile a.b (cell os.profile a.b 8) 8 from .inr (.inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 430)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op h
    rcases List.mem_cons.mp h with rfl|h
    · exact (.inl (g.streamRead (d := 312) (by decide) (by decide)) : reads os.profile a.b (a.b.stream+312) 8)
    · cases List.mem_singleton.mp h;exact (.inl (g.streamRead (d := 312) (by decide) (by decide)) : writes os.profile a.b (a.b.stream+312) 8)
  refine Scoped.cons (g.observed (d := 437)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op h
    rcases List.mem_cons.mp h with rfl|h
    · exact (.inl (g.connRead (d := 2144) (by decide) (by decide)) : reads os.profile a.b (a.b.connection+2144) 8)
    · cases List.mem_singleton.mp h;exact (.inl (g.connRead (d := 2144) (by decide) (by decide)) : writes os.profile a.b (a.b.connection+2144) 8)
  exact .empty

variable {u v ptr off : Address}
open Quic.StreamFree.Registered (written)

def Amount (t : Cpu) (n : Nat) := t.regs.rax = BitVec.ofNat 64 n

theorem bump (e : Loaded l a) (act : Active a s (callOffset .moveData + 5))
    (bank : Installed os.profile a.b m (bytes s.mem) (copySlots a n))
    (head : HeadReg s off) (base : BlockReg s ptr) (selected : Selected s n)
    (cursor : wordAt m (a.b.stream+312) = u)
    (consumed : wordAt m (a.b.connection+2144) = v) :
    ∃ t, Path engine os.profile a.b (counterLog os.profile a.b) s t ∧
      Active a t 444 ∧
      Installed os.profile a.b (counters a.b m u v n) (bytes t.mem) (copySlots a n) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Amount t n := by
  have g := e.geometry
  have rd := g.streamRead (d := 312) (n := 8) (by decide) (by decide)
  have cd := g.connRead (d := 2144) (n := 8) (by decide) (by decide)
  have word := (sameWord g.state rd (bank.state g)).trans cursor
  let u0 := s
  have p0 : s.rip = a.b.entry+425 := act.pc
  have stream := act.stream
  have conn := act.connection
  have d8 : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [act.sp];rfl
  have size : s.mem.readSize .q (s.regs.rsp+8) = BitVec.ofNat 64 n := by
    rw [d8,Quic.TPWrite.X86_64.read_word _ _ (g.frameFit (d := 8) (by cases os <;> decide))]
    have eq : countSlot os.profile = 8 := by cases os <;> rfl
    rw [← eq];exact bank.value _ _ List.mem_cons_self
  have val0 : u0.mem.readSize .q (s.regs.rbp+312) = u := by
    rw [stream,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.stream+312).toNat+8 ≤ 2^64 from subvalid g.state rd)]
    exact word
  have r0 := at_inst425 (s := u0) e act.frame act.live p0
  let u1 := inst425 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,s.regs.rsp+8,8)]⟩] u0 u1 at r0
  rw [p0,d8] at r0
  have p1 : u1.rip = a.b.entry+430 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst430 (s := u1) e act.frame act.live p1
  let u2 := inst430 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.rbp+312,8),(.write,s.regs.rbp+312,8)]⟩] u1 u2 at r1
  rw [p1,stream] at r1
  have p2 : u2.rip = a.b.entry+437 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store0⟩ := store_at e act.frame (t := u2) (x := a.b.stream+312)
    (w := u+BitVec.ofNat 64 n) (.inl rd) (by rw [← stream,← val0,← size];rfl)
  have after := bank.writeState g rd store0
  have val1 : u2.mem.readSize .q (s.regs.rbx+2144) = v := by
    rw [conn,Quic.TPWrite.X86_64.read_word _ _ (show (a.b.connection+2144).toNat+8 ≤ 2^64 from subvalid g.state cd)]
    exact (sameWord g.state cd (after.state g)).trans ((connAfterCursor g _).trans consumed)
  have r2 := at_inst437 (s := u2) e frame act.live p2
  let u3 := inst437 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,7,[(.read,s.regs.rbx+2144,8),(.write,s.regs.rbx+2144,8)]⟩] u2 u3 at r2
  rw [p2,conn] at r2
  have p3 : u3.rip = a.b.entry+444 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨done,store1⟩ := store_at e frame (t := u3) (x := a.b.connection+2144)
    (w := v+BitVec.ofNat 64 n) (.inl cd) (by rw [← conn,← val1,← size];rfl)
  have result := after.writeState g cd store1
  exact ⟨u3,r0.append (r1.append (r2)),
    ⟨done,p3,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    result,head,base,size⟩

end Quic.StreamTell.X86_64

import Proofs.QuicStreamTellX86UnlinkSites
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

def unlinkLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+453,4,[(.read,blockPtr b x,8)]⟩,
   ⟨b.entry+457,7,[(.write,b.stream+304,8)]⟩]

theorem unlinkScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (unlinkLog a.b x) := by
  have g := e.geometry
  have rd : inside a.b.state (blockPtr a.b x) 8 := by simpa using span.field g (d := 0) (by decide)
  refine Scoped.cons (g.observed (d := 453)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x,8)) (show reads os.profile a.b (blockPtr a.b x) 8 from .inl rd))) ?_
  refine Scoped.cons (g.observed (d := 457)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+304,8)) (show writes os.profile a.b (a.b.stream+304) 8 from .inl (g.streamRead (d := 304) (by decide) (by decide))))) ?_
  exact .empty

open Quic.StreamFree.Registered (written)

theorem unlink (e : Loaded l a) (act : Active a s unlinkPC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x))
    (span : BlockSpan a.b x) {next : Address} (link : wordAt m (blockPtr a.b x) = next) :
    ∃ t, Path engine os.profile a.b (unlinkLog a.b x) s t ∧ Active a t 464 ∧
      Installed os.profile a.b (written m (a.b.stream+304) next) (bytes t.mem) (staged a) ∧
      HeadReg t (BitVec.ofNat 64 x.block) := by
  have g := e.geometry
  have rd : inside a.b.state (blockPtr a.b x) 8 := by simpa using span.field g (d := 0) (by decide)
  have wr := g.streamRead (n := 8) (d := 304) (by decide) (by decide)
  have word := (sameWord g.state rd (bank.state g)).trans link
  let u0 := s
  have p0 : s.rip = a.b.entry+453 := act.pc
  have ptr : s.regs.r13 = blockPtr a.b x := base
  have stream : s.regs.rbp = a.b.stream := act.stream
  have value : s.mem.readSize .q (s.regs.r13) = next := by
    rw [ptr,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.state rd)]
    exact word
  have r0 := at_inst453 (s := u0) e act.frame act.live p0
  let u1 := inst453 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.r13,8)]⟩] u0 u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+457 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst457 (s := u1) e act.frame act.live p1
  let u2 := inst457 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.write,s.regs.rbp+304,8)]⟩] u1 u2 at r1
  rw [p1,stream] at r1
  have p2 : u2.rip = a.b.entry+464 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u2) (x := a.b.stream+304)
    (w := next) (.inl wr) (by rw [← stream,← value];rfl)
  exact ⟨u2,r0.append r1,
    ⟨frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,
    bank.writeState g wr store,head⟩

end Quic.StreamTell.X86_64

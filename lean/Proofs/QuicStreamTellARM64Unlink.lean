import Proofs.QuicStreamTellARM64UnlinkSites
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

def unlinkLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+444,4,[(.read,blockPtr b x,8)]⟩,
   ⟨b.entry+448,4,[(.write,b.stream+304,8)]⟩]

theorem unlinkScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped os.profile a.b (unlinkLog a.b x) := by
  have g := e.geometry
  have rd : inside a.b.state (blockPtr a.b x) 8 := by simpa using span.field g (d := 0) (by decide)
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x,8)) (show reads os.profile a.b (blockPtr a.b x) 8 from .inl rd))) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+304,8)) (show writes os.profile a.b (a.b.stream+304) 8 from .inl (g.streamRead (d := 304) (by decide) (by decide))))) ?_
  exact .empty

open Quic.StreamFree.Registered (written)

theorem unlink (e : Loaded l a) (act : Active a s unlinkPC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x))
    (span : BlockSpan a.b x) {next : Address} (link : wordAt m (blockPtr a.b x) = next) :
    ∃ t, Path engine os.profile a.b (unlinkLog a.b x) s t ∧ Active a t 452 ∧
      Installed os.profile a.b (written m (a.b.stream+304) next) (bytes t.mem) (staged a) ∧
      HeadReg t (BitVec.ofNat 64 x.block) := by
  have g := e.geometry
  have rd : inside a.b.state (blockPtr a.b x) 8 := by simpa using span.field g (d := 0) (by decide)
  have wr := g.streamRead (n := 8) (d := 304) (by decide) (by decide)
  have word := (sameWord g.state rd (bank.state g)).trans link
  let u0 := s
  have p0 : s.pc = a.b.entry+444 := act.pc
  have ptr : reg s 22 = blockPtr a.b x := base
  have stream : reg s 20 = a.b.stream := act.stream
  have value : s.mem.read64 (reg s 22) = next := by
    rw [ptr,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.state rd)]
    exact word
  have read : s.mem.canRead (reg s 22+0) 8 = true := by
    rw [show reg s 22+0=reg s 22 by simp];exact act.frame.read e _ _ (by rw [ptr];exact .inl rd)
  have write : s.mem.canWrite (reg s 20+304) 8 = true :=
    act.frame.write e _ _ (by rw [stream];exact .inl wr)
  have r0 := at_inst444 (s := u0) e act.frame act.live p0 read
  let u1 := inst444 u0
  change Path engine os.profile a.b [⟨a.b.entry+444,4,[(.read,reg s 22,8)]⟩] u0 u1 at r0
  rw [ptr] at r0
  have p1 : u1.pc = a.b.entry+448 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst448 (s := u1) e act.frame act.live p1 write
  let u2 := inst448 u1
  change Path engine os.profile a.b [⟨a.b.entry+448,4,[(.write,reg s 20+304,8)]⟩] u1 u2 at r1
  rw [stream] at r1
  have p2 : u2.pc = a.b.entry+452 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e act.frame (t := u2) (x := a.b.stream+304)
    (w := next) (.inl wr) (by rw [← stream,← value];change s.mem.write64 _ (s.mem.read64 (reg s 22+0)) = _;rw [show reg s 22+0=reg s 22 by simp];rfl)
  exact ⟨u2,r0.append r1,
    ⟨frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,
    bank.writeState g wr store,head⟩

end Quic.StreamTell.ARM64

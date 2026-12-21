import Proofs.QuicOnAckARM64AskPeer
import Proofs.QuicOnAckARM64Compare

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

structure Late (a : Invocation os) (q : Request) (m : Bytes) (s : Arm64.State) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b m (bytes s.mem) (saved a.initial)

theorem Sweep.late (h : Sweep a q k m u z s i) : Late a q u s i :=
  ⟨h.active,h.savedBank⟩

def peerPointerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+800,4,[(.read,cell p b 168,8)]⟩,
   ⟨b.entry+804,4,[]⟩]

theorem peerPointerScope (e : Loaded l a) : Scoped os.profile a.b (peerPointerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 800)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 168,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 168) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem peerPointer (e : Loaded l a) (act : Active a q s 800)
    (bank : Installed os.profile a.b u (bytes s.mem) ((168,SpaceID.evidence.offset)::saved a.initial)) :
    ∃ t, Path engine os.profile a.b (peerPointerLog os.profile a.b) s t ∧
      Late a q u t 808 ∧ reg t 0 = (SpaceID.evidence.ptr a.b) := by
  have g := e.geometry
  have loc := g.frameWord (off := 168) (w := 8) (by cases os <;> decide) (by decide)
  have fit0 := subvalid g.scratch loc
  have val0 : s.mem.read64 (s.sp+168) = SpaceID.evidence.offset := by
    erw [act.sp,read_word _ _ fit0]
    exact bank.value _ _ List.mem_cons_self
  let u0 := s
  have p0 : u0.pc = a.b.entry+800 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst800 (s := u0) e act.frame act.live p0 al (act.frame.read e _ _ (by rw [act.sp]; exact .inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) loc)))))
  let u1 := inst800 u0
  change Path engine os.profile a.b [⟨a.b.entry+800,4,[(.read,u0.sp+168,8)]⟩] u0 u1 at r0
  rw [act.sp] at r0
  have p1 : u1.pc = a.b.entry+804 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst804 (s := u1) e act.frame act.live p1
  let u2 := inst804 u1
  change Path engine os.profile a.b [⟨a.b.entry+804,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+808 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank.drop⟩,?_⟩
  change reg s 19+s.mem.read64 (s.sp+168) = _
  rw [act.connection,val0];rfl

end Quic.OnAck.ARM64

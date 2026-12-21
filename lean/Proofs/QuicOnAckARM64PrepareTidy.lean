import Proofs.QuicOnAckARM64GrowthLoop
import Proofs.QuicOnAckTrim
import Proofs.QuicOnAckARM64TimerSites

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat}

structure TidyRegs (a : Invocation os) (ring : Ring) (s : Arm64.State) : Prop where
  metadata : reg s 0 = (a.b.connection+2200)
  records : reg s 1 = (recordBase a.b ring)

def prepareTidyLog (b : Buffers) : List Event :=
  [⟨b.entry+748,4,[]⟩,
   ⟨b.entry+752,4,[(.read,b.connection+2192,8)]⟩,
   ⟨b.entry+756,4,[]⟩]

theorem prepareTidyScope (e : Loaded l a) : Scoped os.profile a.b (prepareTidyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 748)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 752)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2192,8)) (.inl (g.connHit (d := 2192) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 756)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareTidy (e : Loaded l a)
    (h : Sweep a q k m u z s 748) (view : RingView a.b u ring count) :
    ∃ t, Path engine os.profile a.b (prepareTidyLog a.b) s t ∧
      Sweep a q k m u z t 760 ∧ TidyRegs a ring t := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2192) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+748 := act.pc
  have val : s.mem.read64 (reg s 19+2192) = sent a.b u := by
    erw [act.connection,read_word _ _ fit]
    exact h.bank.stateWord g hit
  have r0 := at_inst748 (s := u0) e act.frame act.live p0
  let u1 := inst748 u0
  change Path engine os.profile a.b [⟨a.b.entry+748,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+752 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst752 (s := u1) e act.frame act.live p1 (act.frame.read e (reg s 19+2192) 8 (by rw [act.connection];exact .inl hit))
  let u2 := inst752 u1
  change Path engine os.profile a.b [⟨a.b.entry+752,4,[(.read,reg s 19+2192,8)]⟩] u1 u2 at r1
  rw [act.connection] at r1
  have p2 : u2.pc = a.b.entry+756 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst756 (s := u2) e act.frame act.live p2
  let u3 := inst756 u2
  change Path engine os.profile a.b [⟨a.b.entry+756,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+760 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,⟨?_,?_⟩⟩
  · change reg s 19+2200 = _
    rw [act.connection]
  · change reg s 27+s.mem.read64 (reg s 19+2192) = _
    rw [val,act.arena,view.records]

end Quic.OnAck.ARM64

import Proofs.QuicPacketBuildARM64TokenTest

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def tokenSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+340,4,[(.read,b.connection+328,8)]⟩,
   ⟨b.entry+344,4,[]⟩,
   ⟨b.entry+348,4,[]⟩]

theorem tokenSetupScope (e : Loaded l a) : Scoped os.profile a.b (tokenSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+328,8)) (show reads os.profile a.b (a.b.connection+328) 8 from .inl (g.connectionRead (i := 328) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenSetup (e : Loaded l a) (c : NeedToken a s) :
    ∃ t, Path engine os.profile a.b (tokenSetupLog a.b) s t ∧
      ReadyMove a t .token (tokenMove a.b) (kept a) (sizedBytes a.b (bytes a.initial.mem)) := by
  have g := e.geometry
  have h := c.active
  have hit : inside a.b.state (a.b.connection+328) 8 := g.connectionRead (i := 328) (by decide)
  have fit : (a.b.connection+328).toNat+8 ≤ 2^64 := subvalid g.state hit
  have loc : reg s 19+328 = a.b.connection+328 := by rw [h.connection]
  have value : s.mem.read64 (reg s 19+328) = BitVec.ofNat 64 a.b.tokenOffset := by
    rw [loc,read_word _ _ fit]
    exact c.placed.tokenOffset g e.fields (read_word _ _ fit)
  have p0 : s.pc = a.b.entry+340 := h.pc
  let u1 := inst340 s
  have r0 := at_inst340 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+340,4,[(.read,reg s 19+328,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+344 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst344 u1
  have r1 := at_inst344 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+344,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+348 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst348 u2
  have r2 := at_inst348 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+348,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+352 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨h.frame,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.placed,c.dst,?_,c.token⟩
  change reg s 27+s.mem.read64 (reg s 19+328) = a.b.token
  rw [value,h.arena];rfl

end Quic.PacketBuild.ARM64

import Proofs.QuicPacketBuildARM64Initial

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

def roleLog (b : Buffers) : List Event :=
  [⟨b.entry+220,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+224,4,[(.read,b.connection+336,8)]⟩,
   ⟨b.entry+228,4,[]⟩,
   ⟨b.entry+232,4,[]⟩]

theorem roleScope (e : Loaded l a) : Scoped os.profile a.b (roleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (show reads os.profile a.b (a.b.connection+16) 8 from .inl (g.connectionRead (i := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+336,8)) (show reads os.profile a.b (a.b.connection+336) 8 from .inl (g.connectionRead (i := 336) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roleCost (b : Buffers) : (roleLog b).length ≤ 4 := Nat.le_refl _

theorem rolePath (e : Loaded l a) (c : Positioned a s 220) :
    ∃ t, Path engine os.profile a.b (roleLog a.b) s t ∧
      Positioned a t 236 ∧
      reg t 1 = (BitVec.ofNat 64 (retryCount a.b)) := by
  have g := e.geometry
  have h := c.active
  have roleHit : inside a.b.state (a.b.connection+16) 8 := g.connectionRead (i := 16) (by decide)
  have roleFit : (a.b.connection+16).toNat+8 ≤ 2^64 := subvalid g.state roleHit
  have sizeHit : inside a.b.state (a.b.connection+336) 8 := g.connectionRead (i := 336) (by decide)
  have sizeFit : (a.b.connection+336).toNat+8 ≤ 2^64 := subvalid g.state sizeHit
  have roleLoc : reg s 19+16 = a.b.connection+16 := by rw [h.connection]
  have roleEq : s.mem.read64 (reg s 19+16) = if a.b.client then 0 else 1 := by
    rw [roleLoc,read_word _ _ roleFit]
    exact c.placed.role g e.fields (read_word _ _ roleFit)
  have sizeLoc : reg s 19+336 = a.b.connection+336 := by rw [h.connection]
  have sizeEq : s.mem.read64 (reg s 19+336) = BitVec.ofNat 64 a.b.tokenSize := by
    rw [sizeLoc,read_word _ _ sizeFit]
    exact c.placed.tokenSize g e.fields (read_word _ _ sizeFit)
  have p0 : s.pc = a.b.entry+220 := h.pc
  let u1 := inst220 s
  have r0 := at_inst220 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by change reads _ _ (reg s 19+16) 8;rw [roleLoc];exact .inl roleHit))
  change Path engine os.profile a.b [⟨a.b.entry+220,4,[(.read,reg s 19+16,8)]⟩] s u1 at r0
  rw [roleLoc] at r0
  have p1 : u1.pc = a.b.entry+224 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst224 u1
  have r1 := at_inst224 (s := u1) e h.frame h.live p1 (h.frame.read e _ _ (by change reads _ _ (reg s 19+336) 8;rw [sizeLoc];exact .inl sizeHit))
  change Path engine os.profile a.b [⟨a.b.entry+224,4,[(.read,reg s 19+336,8)]⟩] u1 u2 at r1
  rw [sizeLoc] at r1
  have p2 : u2.pc = a.b.entry+228 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst228 u2
  have r2 := at_inst228 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+228,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+232 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst232 u3
  have r3 := at_inst232 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+236 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨h.frame,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,
    c.sprec,c.placed,c.dst⟩,?_⟩
  change (if ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (reg s 19+16)) (~~~(0#64)) true).2
    then s.mem.read64 (reg s 19+336) else 0) = _
  rw [roleEq,sizeEq,cmpEq,retryCount]
  cases a.b.client <;> rfl

end Quic.PacketBuild.ARM64

import Proofs.QuicPacketBuildX86Initial

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def roleBaseLog (b : Buffers) : List Event :=
  [⟨b.entry+208,2,[]⟩,
   ⟨b.entry+210,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+215,2,[]⟩]

theorem roleBaseScope (e : Loaded l a) : Scoped os.profile a.b (roleBaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (show reads os.profile a.b (a.b.connection+16) 8 from .inl (g.connectionRead (i := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 215)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def roleExtraLog (b : Buffers) : List Event :=
  [⟨b.entry+217,7,[(.read,b.connection+336,8)]⟩]

theorem roleExtraScope (e : Loaded l a) : Scoped os.profile a.b (roleExtraLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 217)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+336,8)) (show reads os.profile a.b (a.b.connection+336) 8 from .inl (g.connectionRead (i := 336) (by decide))))) ?_
  exact .empty

def roleLog (b : Buffers) :=
  roleBaseLog b ++ if b.client then roleExtraLog b else []

theorem roleScope (e : Loaded l a) : Scoped os.profile a.b (roleLog a.b) := by
  refine (roleBaseScope e).append ?_
  split
  · exact roleExtraScope e
  · exact .empty

theorem roleCost (b : Buffers) : (roleLog b).length ≤ 4 := by
  unfold roleLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem rolePath (e : Loaded l a) (c : Positioned a s 208) :
    ∃ t, Path engine os.profile a.b (roleLog a.b) s t ∧
      Positioned a t 224 ∧
      t.regs.rsi = (BitVec.ofNat 64 (retryCount a.b)) := by
  have g := e.geometry
  have h := c.active
  have roleHit : inside a.b.state (a.b.connection+16) 8 := g.connectionRead (i := 16) (by decide)
  have roleFit : (a.b.connection+16).toNat+8 ≤ 2^64 := subvalid g.state roleHit
  have sizeHit : inside a.b.state (a.b.connection+336) 8 := g.connectionRead (i := 336) (by decide)
  have sizeFit : (a.b.connection+336).toNat+8 ≤ 2^64 := subvalid g.state sizeHit
  have roleLoc : s.regs.rbx+16 = a.b.connection+16 := by rw [h.connection]
  have roleEq : s.mem.readSize .q (s.regs.rbx+16) = if a.b.client then 0 else 1 := by
    rw [roleLoc,read_word _ _ roleFit]
    exact c.placed.role g e.fields (read_word _ _ roleFit)
  have sizeLoc : s.regs.rbx+336 = a.b.connection+336 := by rw [h.connection]
  have sizeEq : s.mem.readSize .q (s.regs.rbx+336) = BitVec.ofNat 64 a.b.tokenSize := by
    rw [sizeLoc,read_word _ _ sizeFit]
    exact c.placed.tokenSize g e.fields (read_word _ _ sizeFit)
  have p0 : s.rip = a.b.entry+208 := h.pc
  let u1 := inst208 s
  have r0 := at_inst208 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+210 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst210 u1
  have r1 := at_inst210 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.read,s.regs.rbx+16,8)]⟩] u1 u2 at r1
  rw [p1,roleLoc] at r1
  have p2 : u2.rip = a.b.entry+215 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst215 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst215 u2) at r2
  rw [p2] at r2
  have path : Path engine os.profile a.b (roleBaseLog a.b) s (inst215 u2) :=
    r0.append (r1.append r2)
  have flag : Cc.ne.eval u2.flags = !a.b.client := by
    change (!Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 u1.flags)) = _
    rw [roleEq,cmpEq]
    cases a.b.client <;> decide
  rw [inst215,flag] at path
  cases eq : a.b.client with
  | false =>
    have target : u2.rip+2+7 = a.b.entry+224 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+224) = true :=
      (e.executable _ (g.site (d := 224) (by rw [size os];decide))).2
    rw [eq,if_pos (by decide)] at path
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    simp only [roleLog,retryCount,eq,Bool.false_eq_true,if_false,List.append_nil]
    exact ⟨_,path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed,c.dst⟩,rfl⟩
  | true =>
    have target : u2.rip+2 = a.b.entry+217 := by rw [p2,BitVec.add_assoc];rfl
    rw [eq,if_neg (by decide)] at path
    let z := {u2 with rip := u2.rip+2}
    have r3 := at_inst217 (s := z) e h.frame h.live target
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
    change Path engine os.profile a.b [⟨u2.rip+2,7,[(.read,s.regs.rbx+336,8)]⟩] z (inst217 z) at r3
    rw [target,sizeLoc] at r3
    simp only [roleLog,retryCount,eq,if_true]
    refine ⟨_,path.append r3,⟨⟨h.frame,?_,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed,c.dst⟩,sizeEq⟩
    change u2.rip+2+7 = _
    rw [target,BitVec.add_assoc];rfl

end Quic.PacketBuild.X86_64

import Proofs.QuicPacketBuildX86Four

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

def choiceLog (b : Buffers) : List Event :=
  [⟨b.entry+130,5,[]⟩,
   ⟨b.entry+135,4,[]⟩,
   ⟨b.entry+139,2,[]⟩]

theorem choiceScope (e : Loaded l a) : Scoped os.profile a.b (choiceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 130)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 135)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 139)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def handshakeLog (b : Buffers) : List Event :=
  [⟨b.entry+141,5,[]⟩]

theorem handshakeScope (e : Loaded l a) : Scoped os.profile a.b (handshakeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 141)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagLog (b : Buffers) :=
  choiceLog b ++ if b.space = 1 then handshakeLog b else []

theorem tagScope (e : Loaded l a) : Scoped os.profile a.b (tagLog a.b) := by
  refine (choiceScope e).append ?_
  split
  · exact handshakeScope e
  · exact .empty

theorem tagCost (b : Buffers) : (tagLog b).length ≤ 4 := by
  unfold tagLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem chooseTag (e : Loaded l a) (c : HeaderStart a s 130) (long : a.b.space ≠ 2) :
    ∃ t, Path engine os.profile a.b (tagLog a.b) s t ∧ HeaderStart a t 146 ∧
      (Value.trunc .b t.regs.rax).setWidth 8 = (longTag a.b).toBitVec := by
  have h := c.active
  have g := e.geometry
  let u := inst130 s
  let v := inst135 u
  have r0 := at_inst130 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+135 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst135 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+139 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst139 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (choiceLog a.b) s (inst139 v) := by
    simpa [observe,p1,p2,h.pc,choiceLog] using r0.append (r1.append r2)
  have flag : Cc.ne.eval v.flags = !decide (BitVec.ofNat 64 a.b.space = 1) := by
    change (!Cc.e.eval (Flags.sub .q s.regs.rbp 1 s.flags)) = _
    rw [h.space,cmpEq]
  rw [inst139,flag] at path
  rcases g.longSpace long with eq|eq
  · have target : v.rip+2+5 = a.b.entry+146 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+146) = true :=
      (e.executable _ (g.site (d := 146) (by rw [size os];decide))).2
    rw [eq,if_pos (by decide)] at path
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    rw [tagLog,eq,if_neg (by decide),List.append_nil]
    refine ⟨_,path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.bank,c.dst⟩,?_⟩
    change (Value.trunc .b 195).setWidth 8 = _
    rw [longTag,eq];decide
  · have target : v.rip+2 = a.b.entry+141 := by rw [p2,BitVec.add_assoc];rfl
    rw [eq,if_neg (by decide)] at path
    let z := {v with rip := v.rip+2}
    have r3 := at_inst141 (s := z) e h.frame h.live target
    have tail : Path engine os.profile a.b (handshakeLog a.b) z (inst141 z) := by
      change Path engine os.profile a.b [⟨a.b.entry+141,5,[]⟩] _ _
      rw [← target];exact r3
    rw [tagLog,if_pos eq]
    refine ⟨_,path.append tail,⟨⟨h.frame,?_,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.bank,c.dst⟩,?_⟩
    · change v.rip+2+5 = _
      rw [target,BitVec.add_assoc];rfl
    · change (Value.trunc .b 227).setWidth 8 = _
      rw [longTag,eq];decide

end Quic.PacketBuild.X86_64

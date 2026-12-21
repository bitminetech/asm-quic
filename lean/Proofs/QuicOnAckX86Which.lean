import Proofs.QuicOnAckX86Trailer

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

private theorem lowSpace (w : Address) : Value.trunc .d (Value.trunc .d w &&& 3) = w &&& 3 := by
  simp only [Value.trunc,Size.mask]
  rw [BitVec.and_assoc,BitVec.and_assoc];rfl

def whichLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+214,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+218,3,[]⟩,
   ⟨b.entry+221,3,[]⟩,
   ⟨b.entry+224,2,[]⟩]

theorem whichScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (whichLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 214)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 218)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 221)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem which (e : Loaded l a) (h : Walking a q k m u z v n s 214) (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (whichLog a.b v) s t ∧
      Walking a q k m u z v n t (if row.space ≠ q.space then 305 else 226) := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+214 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    erw [h.ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst214 (s := u0) e act.frame act.live p0
  let u1 := inst214 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,h.ptr] at r0
  have p1 : u1.rip = a.b.entry+218 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst218 (s := u1) e act.frame act.live p1
  let u2 := inst218 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+221 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst221 (s := u2) e act.frame act.live p2
  let u3 := inst221 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+224 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u3.flags = decide (row.space ≠ q.space) := by
    change Cc.ne.eval (Flags.sub .q (Value.trunc .d (Value.trunc .d (s.mem.readSize .q (s.regs.rax+16)) &&& 3)) s.regs.rbp u2.flags) = _
    rw [cmpNE,lowSpace,val,act.space];rfl
  have r3 := at_inst224 (s := u3) e act.frame act.live p3
  simp only [inst224,check,decide_eq_true_eq] at r3
  by_cases take : row.space ≠ q.space
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+305) = true :=
      (e.executable _ (e.geometry.site (d := 305) (by rw [size os];decide))).2
    have tgt : u3.rip+2+(79) = a.b.entry+305 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    let t := {u3 with rip := a.b.entry+305}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.ptr,h.left⟩⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+2 = a.b.entry+226 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with rip := a.b.entry+226}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.ptr,h.left⟩⟩

end Quic.OnAck.X86_64

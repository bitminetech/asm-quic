import Proofs.QuicOnAckX86HistoryProbeRead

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

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def belowLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+250,3,[(.read,pair b i,8)]⟩,
   ⟨b.entry+253,2,[]⟩]

theorem belowScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped os.profile a.b (belowLog a.b i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 250)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,pair a.b i,8)) (.inr (.inr (.inl (data.left g)))))) ?_
  refine Scoped.cons (g.observed (d := 253)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem below (e : Loaded l a) (h : Cursor a q m v s 250 (i+1))
    (data : PairData a.b m i row) (lower : s.regs.r9 = (pair a.b i)) :
    ∃ t, Path engine os.profile a.b (belowLog a.b i) s t ∧
      Cursor a q m v t (if v.pn.toNat < row.smallest then 232 else 255) (i+1) ∧
      t.regs.r9 = (pair a.b i) := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+250 := act.pc
  have loaded : (s.mem.readSize .q (s.regs.r9)).toNat = row.smallest := by
    erw [lower,read_word _ _ (subvalid e.geometry.pairs (data.left e.geometry))]
    change (wordAt (bytes s.mem) (pair a.b i)).toNat = _
    rw [h.mem,data.low]
  have r0 := at_inst250 (s := u0) e act.frame act.live p0
  let u1 := inst250 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,3,[(.read,u0.regs.r9,8)]⟩] u0 u1 at r0
  rw [p0,lower] at r0
  have p1 : u1.rip = a.b.entry+253 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.b.eval u1.flags = decide (v.pn.toNat < row.smallest) := by
    change Cc.b.eval (Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r9)) s.flags) = _
    rw [unsignedBelow,h.pn,loaded]
  have r1 := at_inst253 (s := u1) e act.frame act.live p1
  simp only [inst253,test,decide_eq_true_eq] at r1
  by_cases take : v.pn.toNat < row.smallest
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+232) = true :=
      (e.executable _ (e.geometry.site (d := 232) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(-23) = a.b.entry+232 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+232}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.progress,h.index⟩,lower⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+(2) = a.b.entry+255 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+255}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.progress,h.index⟩,lower⟩

def aboveLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+255,4,[(.read,pair b i+8,8)]⟩,
   ⟨b.entry+259,2,[]⟩]

theorem aboveScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped os.profile a.b (aboveLog a.b i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 255)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,pair a.b i+8,8)) (.inr (.inr (.inl (data.right g)))))) ?_
  refine Scoped.cons (g.observed (d := 259)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem above (e : Loaded l a) (h : Cursor a q m v s 255 (i+1))
    (data : PairData a.b m i row) (upper : s.regs.r9 = (pair a.b i)) :
    ∃ t, Path engine os.profile a.b (aboveLog a.b i) s t ∧
      Cursor a q m v t (if row.largest < v.pn.toNat then 232 else 261) (i+1) := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+255 := act.pc
  have loaded : (s.mem.readSize .q (s.regs.r9+8)).toNat = row.largest := by
    erw [upper,read_word _ _ (subvalid e.geometry.pairs (data.right e.geometry))]
    change (wordAt (bytes s.mem) (pair a.b i+8)).toNat = _
    rw [h.mem,data.high]
  have r0 := at_inst255 (s := u0) e act.frame act.live p0
  let u1 := inst255 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.r9+8,8)]⟩] u0 u1 at r0
  rw [p0,upper] at r0
  have p1 : u1.rip = a.b.entry+259 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.a.eval u1.flags = decide (row.largest < v.pn.toNat) := by
    rw [show Cc.a.eval u1.flags = (!Cc.be.eval u1.flags) by simp [Cc.eval]]
    change (!Cc.be.eval (Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r9+8)) s.flags)) = _
    rw [cmpLE,h.pn,loaded]
    by_cases le : v.pn.toNat ≤ row.largest
    · rw [decide_eq_true le,decide_eq_false (Nat.not_lt.mpr le)];rfl
    rw [decide_eq_false le,decide_eq_true (Nat.lt_of_not_ge le)];rfl
  have r1 := at_inst259 (s := u1) e act.frame act.live p1
  simp only [inst259,test,decide_eq_true_eq] at r1
  by_cases take : row.largest < v.pn.toNat
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+232) = true :=
      (e.executable _ (e.geometry.site (d := 232) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(-29) = a.b.entry+232 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+232}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.progress,h.index⟩⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+(2) = a.b.entry+261 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+261}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.progress,h.index⟩⟩


end HistoryProbe
end Quic.OnAck.X86_64

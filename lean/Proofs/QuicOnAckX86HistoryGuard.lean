import Proofs.QuicOnAckX86Sweep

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

def sentBaseLog (b : Buffers) : List Event :=
  [⟨b.entry+166,7,[(.read,b.connection+2192,8)]⟩,
   ⟨b.entry+173,3,[]⟩,
   ⟨b.entry+176,6,[]⟩]

theorem sentBaseScope (e : Loaded l a) : Scoped os.profile a.b (sentBaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 166)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2192,8)) (.inl (g.connHit (d := 2192) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 173)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sentBase (e : Loaded l a) (h : Sweep a q k m u z s 166) :
    ∃ t, Path engine os.profile a.b (sentBaseLog a.b) s t ∧
      Sweep a q k m u z t (if sent a.b u = 0 then 314 else 182) ∧ t.regs.r9 = (sent a.b u) := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+166 := act.pc
  have g := e.geometry
  have hit := g.connHit (d := 2192) (n := 8) (by decide) (by decide)
  have value : s.mem.readSize .q (s.regs.rbx+2192) = sent a.b u := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 2192) (by decide)
  have r0 := at_inst166 (s := u0) e act.frame act.live p0
  let u1 := inst166 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,u0.regs.rbx+2192,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+173 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst173 (s := u1) e act.frame act.live p1
  let u2 := inst173 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+176 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : Cc.e.eval u2.flags = decide (sent a.b u = 0) := by
    change Cc.e.eval (Flags.logic .q u1.regs.r9 u1.undefBit.1 u1.flags) = _
    have eq : u1.regs.r9 = sent a.b u := value
    rw [testBit,eq]
  have r2 := at_inst176 (s := u2) e act.frame act.live p2
  simp only [inst176,test,decide_eq_true_eq] at r2
  by_cases take : sent a.b u = 0
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+314) = true :=
      (e.executable _ (e.geometry.site (d := 314) (by rw [size os];decide))).2
    have tgt : u2.rip+6+(132) = a.b.entry+314 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+314}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,value⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+6 = a.b.entry+182 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+182}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,value⟩

def rowCountLog (b : Buffers) : List Event :=
  [⟨b.entry+209,3,[]⟩,
   ⟨b.entry+212,2,[]⟩]

theorem rowCountScope (e : Loaded l a) : Scoped os.profile a.b (rowCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 209)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rowCount (e : Loaded l a) (h : Walking a q k m u z v n s 209) :
    ∃ t, Path engine os.profile a.b (rowCountLog a.b) s t ∧
      Walking a q k m u z v n t (if n = 0 then 314 else 214) := by
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+209 := act.pc
  have r0 := at_inst209 (s := u0) e act.frame act.live p0
  let u1 := inst209 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+212 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.e.eval u1.flags = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .q u0.regs.rdi u0.undefBit.1 u0.flags) = _
    have eq : u0.regs.rdi = n := h.left
    rw [testBit,eq]
  have r1 := at_inst212 (s := u1) e act.frame act.live p1
  simp only [inst212,test,decide_eq_true_eq] at r1
  by_cases take : n = 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+314) = true :=
      (e.executable _ (e.geometry.site (d := 314) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(100) = a.b.entry+314 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+314}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.ptr,h.left⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+214 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+214}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.ptr,h.left⟩

end Quic.OnAck.X86_64

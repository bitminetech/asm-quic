import Proofs.QuicOnAckX86Finish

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



theorem unsignedBelow (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  change (Flags.sub .q x y f).cf = _
  simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]


theorem sameValue (x y : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

theorem testBit (v : Val) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q v u f) = decide (v = 0) := by
  have mask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
  try exact Bool.eq_iff_iff.mpr (by simp)

def gateLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+38,4,[(.write,b.fp p,8)]⟩,
   ⟨b.entry+42,9,[(.write,b.fp p+16,8)]⟩,
   ⟨b.entry+51,3,[]⟩,
   ⟨b.entry+54,6,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped os.profile a.b (gateLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 38)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.fp os.profile,8)) (by simpa [cell] using (show writes os.profile a.b (cell os.profile a.b 0) 8 from .inr (g.frameWord (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 42)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.fp os.profile+16,8)) (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 51)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem gate (e : Loaded l a) {q : Request} (act : Active a q s 38)
    (bank : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (saved a.initial))
    (delay : s.regs.rcx = q.delay) :
    ∃ t, Path engine os.profile a.b (gateLog os.profile a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        ((16,0)::(0,q.delay)::saved a.initial) ∧
      Active a q t (if q.count = 0 then 927 else 60) := by
  have g := e.geometry
  have sp := act.sp
  have pc : s.rip = a.b.entry+38 := act.pc
  have r0 := at_inst38 e act.frame act.live pc
  let u1 := inst38 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.write,s.regs.rsp,8)]⟩] s u1 at r0
  rw [pc,sp] at r0
  have ok0 : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  obtain ⟨f1,m1⟩ := store_at (t := u1) (w := q.delay) e act.frame ok0 (by
    simp only [u1,inst38,sp,delay,cell];simp)
  have b1 := bank.push g (i := 0) (by cases os <;> decide) (by decide)
    (by simp [saved]) m1
  have p1 : u1.rip = a.b.entry+42 := by
    change s.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have r1 := at_inst42 (s := u1) e f1 act.live p1
  let u2 := inst42 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,s.regs.rsp+16,8)]⟩] u1 u2 at r1
  rw [p1,sp] at r1
  have ok1 : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  obtain ⟨f2,m2⟩ := store_at (t := u2) (w := 0) e f1 ok1 (by
    change u1.mem.writeSize .q (s.regs.rsp+16) 0 = _
    rw [sp];rfl)
  have b2 := b1.push g (i := 16) (by cases os <;> decide) (by decide)
    (by simp [saved]) m2
  have p2 : u2.rip = a.b.entry+51 := by
    change u1.rip+9 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst51 (s := u2) e f2 act.live p2
  let u3 := inst51 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+54 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have test : Cc.e.eval u3.flags = decide (q.count = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.r13 u2.undefBit.1 u2.flags) = _
    rw [act.count,testBit]
  have r3 := at_inst54 (s := u3) e f2 act.live p3
  simp only [inst54,test,decide_eq_true_eq] at r3
  by_cases take : q.count = 0
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+927) = true :=
      (e.executable _ (g.site (d := 927) (by rw [size os];decide))).2
    have tgt : u3.rip+6+867 = a.b.entry+927 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    let t := {u3 with rip := a.b.entry+927}
    change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append r3)),b2,
      f2,rfl,sp,act.arena,act.ranges,act.space,act.count,act.connection,
      act.live,act.direction,act.ambient⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+6 = a.b.entry+60 := by rw [p3,BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with rip := a.b.entry+60}
    change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append r3)),b2,
      f2,rfl,sp,act.arena,act.ranges,act.space,act.count,act.connection,
      act.live,act.direction,act.ambient⟩

end Quic.OnAck.X86_64

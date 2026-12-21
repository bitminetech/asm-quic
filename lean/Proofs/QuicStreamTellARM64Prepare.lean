import Proofs.QuicStreamTellReadWord
import Proofs.QuicStreamTellARM64InputSites
import Proofs.QuicStreamTellARM64Prologue

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def prepareLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+28,4,[]⟩,
   ⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[]⟩,
   ⟨b.entry+40,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+44,4,[]⟩,
   ⟨b.entry+48,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+52,4,[]⟩,
   ⟨b.entry+56,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+60,4,[(.write,cell p b 120,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 28)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 120,8)) (g.cellWrite (i := 120) (by cases os <;> decide)))) ?_
  exact .empty

def staged (a : Invocation os) :=
  (120, BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve) :: initialSlots a.initial

theorem prepare (e : Loaded l a) (c : Children Arm64.State) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Framed a t ∧ t.sp = a.b.fp os.profile ∧ t.pc = a.b.entry + 64 ∧
      reg t 27 = a.b.arena ∧ reg t 28 = a.b.actions ∧ reg t 26 = a.b.freed ∧
      reg t 19 = a.b.connection ∧ reg t 20 = a.b.stream ∧
      t.status = .Running ∧ t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,actions,freed,live,vec,plat⟩ := prologue e c
  have g := e.geometry
  obtain ⟨inputs⟩ := e.fields
  let u1 := inst28 u0
  have r0 := at_inst28 (s := u0) e f0 live p0
  change Path engine os.profile a.b [⟨a.b.entry+28,4,[]⟩] u0 u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+32 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst32 u1
  have r1 := at_inst32 (s := u1) e f1 live p1
  change Path engine os.profile a.b [⟨a.b.entry+32,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+36 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst36 u2
  have r2 := at_inst36 (s := u2) e f2 live p2
  change Path engine os.profile a.b [⟨a.b.entry+36,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry+40 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst40 u3
  have loc0 : reg u3 1 = a.b.request := by
    change reg u0 1 = _
    rw [request]
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have val0 : u3.mem.read64 (reg u3 1+0) = BitVec.ofNat 64 a.b.layout.conn := by
    rw [loc0,show a.b.request + 0 = a.b.request by simp,read_word _ _ fit0]
    exact bank.conn g inputs
  have r3 := at_inst40 (s := u3) e f3 live p3
    (f3.read e _ _ (by rw [loc0,show a.b.request + 0 = a.b.request by simp];exact .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))
  change Path engine os.profile a.b [⟨a.b.entry+40,4,[(.read,reg u3 1,8)]⟩] u3 u4 at r3
  rw [loc0] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry+44 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst44 u4
  have r4 := at_inst44 (s := u4) e f4 live p4
  change Path engine os.profile a.b [⟨a.b.entry+44,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry+48 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst48 u5
  have loc8 : reg u5 1+8 = a.b.request+8 := by
    change reg u0 1+8 = _
    rw [request]
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have val8 : u5.mem.read64 (reg u5 1+8) = BitVec.ofNat 64 a.b.layout.stream := by
    rw [loc8,read_word _ _ fit8]
    exact bank.slot g inputs
  have r5 := at_inst48 (s := u5) e f5 live p5
    (f5.read e _ _ (by rw [loc8];exact .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))
  change Path engine os.profile a.b [⟨a.b.entry+48,4,[(.read,reg u5 1+8,8)]⟩] u5 u6 at r5
  rw [loc8] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry+52 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst52 u6
  have r6 := at_inst52 (s := u6) e f6 live p6
  change Path engine os.profile a.b [⟨a.b.entry+52,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry+56 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst56 u7
  have loc16 : reg u7 1+16 = a.b.request+16 := by
    change reg u0 1+16 = _
    rw [request]
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have val16 : u7.mem.read64 (reg u7 1+16) = BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve := by
    rw [loc16,read_word _ _ fit16]
    exact bank.reserve g
  have r7 := at_inst56 (s := u7) e f7 live p7
    (f7.read e _ _ (by rw [loc16];exact .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))
  change Path engine os.profile a.b [⟨a.b.entry+56,4,[(.read,reg u7 1+16,8)]⟩] u7 u8 at r7
  rw [loc16] at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.pc = a.b.entry+60 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst60 u8
  have addr8 : u8.sp+120 = cell os.profile a.b 120 := by
    change u0.sp+120 = _
    rw [sp]
    rfl
  have wr8 := g.cellWrite (i := 120) (by cases os <;> decide)
  have r8 := at_inst60 (s := u8) e f8 live p8
    (by apply Quic.StreamAdvance.ARM64.spAligned_of_mod; change u0.sp.toNat % 16 = 0;rw [sp]; exact g.fp_aligned)
    (f8.write e _ _ (by rw [addr8]; exact wr8))
  change Path engine os.profile a.b [⟨a.b.entry+60,4,[(.write,u8.sp+120,8)]⟩] u8 u9 at r8
  rw [addr8] at r8
  have src8 : reg u8 9 = BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve := val16
  obtain ⟨f9,m8⟩ := store_at e f8 (t := u9) (w := BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve) wr8
    (by rw [← addr8, ← src8]; rfl)
  have done := bank.push g (i := 120) (by cases os <;> decide) (by decide)
    (by simp [initialSlots,saved]) m8
  have p9 : u9.pc = a.b.entry+64 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  have conn : reg u9 19 = a.b.connection := by
    change reg u0 0 + u3.mem.read64 (reg u3 1+0) = _
    rw [val0,arena];rfl
  have stream : reg u9 20 = a.b.stream := by
    change reg u0 0 + u5.mem.read64 (reg u5 1+8) = _
    rw [val8,arena];rfl
  exact ⟨u0,u9,beg,r0.append (r1.append (r2.append (r3.append (r4.append
    (r5.append (r6.append (r7.append r8))))))),done,f9,sp,p9,
    arena,actions,freed,conn,stream,live,vec,plat⟩

end Quic.StreamTell.ARM64

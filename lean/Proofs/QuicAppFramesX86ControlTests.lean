import Proofs.QuicAppFramesX86GuardSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu} {n : Nat}

def guardWord (b : Buffers) (s : Cpu) :=
  s.mem.readSize .q (b.connection+72)

theorem unsignedCarry (x y : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  have cf : (Flags.sub .q x y f).cf = decide (x.toNat < y.toNat) := by
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  simp only [Cc.eval,cf]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h,show ¬ x.toNat < y.toNat by omega]
  · simp [h,show x.toNat < y.toNat by omega]

theorem below (x y : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  have carry := unsignedCarry x y f
  change (!Cc.b.eval (Flags.sub .q x y f)) = _ at carry
  cases eq : Cc.b.eval (Flags.sub .q x y f) <;> rw [eq] at carry <;> simp_all <;> omega

theorem logicZero (x : Val) (bit : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q x bit f) = decide (x = 0) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  apply Bool.eq_iff_iff.mpr
  simp

theorem logicNonzero (x : Val) (bit : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q x bit f) = decide (x ≠ 0) := by
  change (!Cc.e.eval (Flags.logic .q x bit f)) = _
  rw [logicZero]
  simp

theorem flagRange {p : Quic.Put24.Contract.Profile} {b : Buffers} (g : Geometry p b) :
    Quic.HeapFree.Registered.inside b.state (b.connection+72) 8 ∧ (b.connection+72).toNat%8 = 0 :=
  ⟨g.connectionRead (i := 72) (by decide),g.connectionAligned (d := 72) (by decide) (by decide)⟩

def flagDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+68,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+76,2,[]⟩]

theorem flagDoneScope (e : Loaded l a) : Scoped os.profile a.b (flagDoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagDone (e : Loaded l a) (h : Active a s 68 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagDoneLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 64 = 0 then 182 else 78) n := by
  have p0 : s.rip = a.b.entry + 68 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst68 s
  have r0 := at_inst68 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 76 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst76 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst76 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagDoneLog a.b) s (inst76 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 64 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 64) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst76,branch] at path
  by_cases chosen : flags &&& 64 = 0
  · have target : u1.rip+2+104 = a.b.entry+182 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+182) = true :=
      (e.executable _ (e.geometry.site (d := 182) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+78 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def flagResponseLog (b : Buffers) : List Event :=
  [⟨b.entry+182,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+190,2,[]⟩]

theorem flagResponseScope (e : Loaded l a) : Scoped os.profile a.b (flagResponseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 182)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 190)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagResponse (e : Loaded l a) (h : Active a s 182 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagResponseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 16384 = 0 then 288 else 192) n := by
  have p0 : s.rip = a.b.entry + 182 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst182 s
  have r0 := at_inst182 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 190 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst190 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst190 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagResponseLog a.b) s (inst190 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 16384 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 16384) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst190,branch] at path
  by_cases chosen : flags &&& 16384 = 0
  · have target : u1.rip+2+96 = a.b.entry+288 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+288) = true :=
      (e.executable _ (e.geometry.site (d := 288) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+192 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomResponseLog (b : Buffers) : List Event :=
  [⟨b.entry+192,3,[]⟩,
   ⟨b.entry+195,3,[]⟩,
   ⟨b.entry+198,4,[]⟩,
   ⟨b.entry+202,2,[]⟩]

theorem roomResponseScope (e : Loaded l a) : Scoped os.profile a.b (roomResponseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 195)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 198)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 202)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomResponse (e : Loaded l a) (h : Active a s 192 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomResponseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 288 else 204) n := by
  have p0 : s.rip = a.b.entry + 192 := h.pc
  let u1 := inst192 s
  have r0 := at_inst192 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 195 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst195 u1
  have r1 := at_inst195 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 198 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst198 u2
  have r2 := at_inst198 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 202 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst202 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 (inst202 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomResponseLog a.b) s (inst202 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 9) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 9 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst202,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u3.rip+2+84 = a.b.entry+288 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+288) = true :=
      (e.executable _ (e.geometry.site (d := 288) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+2 = a.b.entry+204 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomRetireLog (b : Buffers) : List Event :=
  [⟨b.entry+310,3,[]⟩,
   ⟨b.entry+313,3,[]⟩,
   ⟨b.entry+316,4,[]⟩,
   ⟨b.entry+320,6,[]⟩]

theorem roomRetireScope (e : Loaded l a) : Scoped os.profile a.b (roomRetireLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 310)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 313)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomRetire (e : Loaded l a) (h : Active a s 310 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomRetireLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 485 else 326) n := by
  have p0 : s.rip = a.b.entry + 310 := h.pc
  let u1 := inst310 s
  have r0 := at_inst310 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 313 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst313 u1
  have r1 := at_inst313 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 316 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst316 u2
  have r2 := at_inst316 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 320 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst320 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst320 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomRetireLog a.b) s (inst320 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 9) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 9 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst320,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u3.rip+6+159 = a.b.entry+485 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+485) = true :=
      (e.executable _ (e.geometry.site (d := 485) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+326 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def flagDataLog (b : Buffers) : List Event :=
  [⟨b.entry+485,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+493,6,[]⟩]

theorem flagDataScope (e : Loaded l a) : Scoped os.profile a.b (flagDataLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 485)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 493)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagData (e : Loaded l a) (h : Active a s 485 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagDataLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 128 = 0 then 670 else 499) n := by
  have p0 : s.rip = a.b.entry + 485 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst485 s
  have r0 := at_inst485 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 493 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst493 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst493 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagDataLog a.b) s (inst493 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 128 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 128) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst493,branch] at path
  by_cases chosen : flags &&& 128 = 0
  · have target : u1.rip+6+171 = a.b.entry+670 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+670) = true :=
      (e.executable _ (e.geometry.site (d := 670) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+499 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomDataLog (b : Buffers) : List Event :=
  [⟨b.entry+499,3,[]⟩,
   ⟨b.entry+502,3,[]⟩,
   ⟨b.entry+505,4,[]⟩,
   ⟨b.entry+509,6,[]⟩]

theorem roomDataScope (e : Loaded l a) : Scoped os.profile a.b (roomDataLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 499)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 502)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 505)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 509)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomData (e : Loaded l a) (h : Active a s 499 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomDataLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 670 else 515) n := by
  have p0 : s.rip = a.b.entry + 499 := h.pc
  let u1 := inst499 s
  have r0 := at_inst499 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 502 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst502 u1
  have r1 := at_inst502 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 505 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst505 u2
  have r2 := at_inst505 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 509 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst509 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst509 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomDataLog a.b) s (inst509 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 9) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 9 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst509,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u3.rip+6+155 = a.b.entry+670 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+670) = true :=
      (e.executable _ (e.geometry.site (d := 670) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+515 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def flagStreamsLog (b : Buffers) : List Event :=
  [⟨b.entry+670,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+678,6,[]⟩]

theorem flagStreamsScope (e : Loaded l a) : Scoped os.profile a.b (flagStreamsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 670)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 678)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagStreams (e : Loaded l a) (h : Active a s 670 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagStreamsLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 256 = 0 then 855 else 684) n := by
  have p0 : s.rip = a.b.entry + 670 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst670 s
  have r0 := at_inst670 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 678 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst678 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst678 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagStreamsLog a.b) s (inst678 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 256 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 256) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst678,branch] at path
  by_cases chosen : flags &&& 256 = 0
  · have target : u1.rip+6+171 = a.b.entry+855 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+855) = true :=
      (e.executable _ (e.geometry.site (d := 855) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+684 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomStreamsLog (b : Buffers) : List Event :=
  [⟨b.entry+684,3,[]⟩,
   ⟨b.entry+687,3,[]⟩,
   ⟨b.entry+690,4,[]⟩,
   ⟨b.entry+694,6,[]⟩]

theorem roomStreamsScope (e : Loaded l a) : Scoped os.profile a.b (roomStreamsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 687)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 690)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 694)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomStreams (e : Loaded l a) (h : Active a s 684 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomStreamsLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 9 then 855 else 700) n := by
  have p0 : s.rip = a.b.entry + 684 := h.pc
  let u1 := inst684 s
  have r0 := at_inst684 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 687 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst687 u1
  have r1 := at_inst687 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 690 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst690 u2
  have r2 := at_inst690 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 694 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst694 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst694 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomStreamsLog a.b) s (inst694 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (a.b.q.room - n < 9) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 9 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst694,branch] at path
  by_cases chosen : a.b.q.room - n < 9
  · have target : u3.rip+6+155 = a.b.entry+855 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+855) = true :=
      (e.executable _ (e.geometry.site (d := 855) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+700 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.AppFrames.X86_64

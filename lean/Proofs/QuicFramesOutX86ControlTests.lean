import Proofs.QuicFramesOutGuard
import Proofs.QuicFramesOutX86GuardSites

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
  ⟨g.connectionRead (i := 72) (by decide),g.connAligned (i := 72) (by decide) (by decide)⟩

def flagCloseLog (b : Buffers) : List Event :=
  [⟨b.entry+283,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+291,6,[]⟩]

theorem flagCloseScope (e : Loaded l a) : Scoped os.profile a.b (flagCloseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 283)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 291)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flagClose (e : Loaded l a) (h : Active a s 283 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (flagCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 512 = 0 then 1242 else 297) n := by
  have p0 : s.rip = a.b.entry + 283 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst283 s
  have r0 := at_inst283 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 291 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst291 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 (inst291 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (flagCloseLog a.b) s (inst291 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 512 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 512) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst291,branch] at path
  by_cases chosen : flags &&& 512 = 0
  · have target : u1.rip+6+945 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1242) = true :=
      (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+6 = a.b.entry+297 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def roomCloseLog (b : Buffers) : List Event :=
  [⟨b.entry+297,3,[]⟩,
   ⟨b.entry+300,3,[]⟩,
   ⟨b.entry+303,4,[]⟩,
   ⟨b.entry+307,6,[]⟩]

theorem roomCloseScope (e : Loaded l a) : Scoped os.profile a.b (roomCloseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 297)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 303)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 307)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem roomClose (e : Loaded l a) (h : Active a s 297 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine os.profile a.b (roomCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if 1184 - (a.b.start + n) < 24 then 1242 else 313) n := by
  have p0 : s.rip = a.b.entry + 297 := h.pc
  let u1 := inst297 s
  have r0 := at_inst297 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 300 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst300 u1
  have r1 := at_inst300 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 303 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst303 u2
  have r2 := at_inst303 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 307 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst307 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 (inst307 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (roomCloseLog a.b) s (inst307 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.b.eval u3.flags = decide (1184 - (a.b.start + n) < 24) := by
    change Cc.b.eval (Flags.sub .q (s.regs.r13-s.regs.r12) 24 u2.flags) = _
    rw [below,h.limit,h.cursor,roomNat fit]; rfl
  rw [inst307,branch] at path
  by_cases chosen : 1184 - (a.b.start + n) < 24
  · have target : u3.rip+6+929 = a.b.entry+1242 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1242) = true :=
      (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+313 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64

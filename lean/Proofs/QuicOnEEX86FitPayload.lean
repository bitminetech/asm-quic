import Proofs.QuicOnEEX86PayloadSites

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

theorem unsignedHi (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have h := different a b f
  have k := unsignedCarry a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (!((Flags.sub .q a b f).cf)) = _ at k
  change ((!((Flags.sub .q a b f).cf)) && (!((Flags.sub .q a b f).zf))) = _
  rw [h,k]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,←BitVec.toNat_inj]
  omega

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {xs : Wire} {tag n : Nat}

def fitLog (b : Buffers) : List Event :=
  [⟨b.entry+375,3,[]⟩,
   ⟨b.entry+378,3,[]⟩,
   ⟨b.entry+381,3,[]⟩,
   ⟨b.entry+384,6,[]⟩]

theorem fitScope (e : Loaded l a) : Scoped os.profile a.b (fitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 375)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 378)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 381)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fitPayload (e : Loaded l a) (c : Children Cpu)
    (h : ValueAt a s 375 cur xs q mark n) (key : TagAt a s tag) :
    ∃ t, Route engine os.profile a.b c ((fitLog a.b).map Observation.step) s t ∧
      ValueAt a t (if xs.length < n then 548 else 390) cur xs q mark n ∧
      TagAt a t tag := by
  have g := h.scan
  have f := g.exit
  have count : (BitVec.ofNat 64 n).toNat = n := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 : s.rip = a.b.entry + 375 := f.pc
  have r0 := at_inst375 (s := s) e f.frame f.live p0
  let u1 := inst375 s
  have p1 : u1.rip = a.b.entry + 378 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst378 (s := u1) e f.frame f.live p1
  let u2 := inst378 u1
  have p2 : u2.rip = a.b.entry + 381 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst381 (s := u2) e f.frame f.live p2
  let u3 := inst381 u2
  have p3 : u3.rip = a.b.entry + 384 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst384 (s := u3) e f.frame f.live p3
  have path : Path engine os.profile a.b (fitLog a.b) s (inst384 u3) := by
    simpa [observe,fitLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append (r3)))
  have flag : Cc.a.eval u3.flags = decide (xs.length < n) := by
    change Cc.a.eval (Flags.sub .q s.regs.rdx (s.regs.r13-s.regs.rax) u2.flags) = _
    rw [unsignedHi,g.limit,h.next,h.value,h.input.remaining,count]
  have run := Route.block (c := c) path (fitScope e)
  rw [inst384,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u3.rip + 6 + 158 = a.b.entry + 548 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+548) = true :=
      (e.executable _ (e.geometry.site (d := 548) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input,h.next,h.value,h.bound⟩,key⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 390 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input,h.next,h.value,h.bound⟩,key⟩

end Quic.OnEE.X86_64

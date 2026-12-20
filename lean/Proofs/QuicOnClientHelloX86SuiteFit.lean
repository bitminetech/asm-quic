import Proofs.QuicOnClientHelloAddressing
import Proofs.QuicOnClientHelloX86SuiteSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def fitLog (b : Buffers) : List Event :=
  [⟨b.entry+360,4,[]⟩,
   ⟨b.entry+364,3,[]⟩,
   ⟨b.entry+367,6,[]⟩]

theorem fitScope (e : Loaded l a) : Scoped os.profile a.b (fitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 367)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fitSuites (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Cpu)
    {xs : Wire} {n : Nat} (h : SuiteLengthAt a s xs 360)
    (value : s.regs.rdx = (BitVec.ofNat 64 n)) (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((fitLog a.b).map Observation.step) s t ∧
      SuiteLengthAt a t xs (if xs.length < n then 2464 else 373) ∧
      t.regs.r12 = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
  have f := h.exit
  have p0 : s.rip = a.b.entry + 360 := f.pc
  have r0 := at_inst360 (s := s) e f.frame f.live p0
  let u1 := inst360 s
  have p1 : u1.rip = a.b.entry + 364 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst364 (s := u1) e f.frame f.live p1
  let u2 := inst364 u1
  have p2 : u2.rip = a.b.entry + 367 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst367 (s := u2) e f.frame f.live p2
  have path : Path engine os.profile a.b (fitLog a.b) s (inst367 u2) := by
    simpa [observe,fitLog,p0,p1,p2] using r0.append (r1.append (r2))
  have flag : Cc.a.eval u2.flags = decide (xs.length < n) := by
    change Cc.a.eval (Flags.sub .q (s.regs.rax+s.regs.rdx) s.regs.r13 s.flags) = _
    rw [unsignedHi,h.limit,h.next,value]
    simp only [h.tail.pastEnd room bound]
  have computed : s.regs.rax+s.regs.rdx = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
    rw [h.next,value]
  have run := Route.block (c := c) path (fitScope e)
  rw [inst367,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u2.rip + 6 + 2091 = a.b.entry + 2464 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.tail,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩,computed⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u2.rip + 6 = a.b.entry + 373 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.tail,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩,computed⟩

end Quic.OnClientHello.X86_64

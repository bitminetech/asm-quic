import Proofs.QuicPacketBuildRecord
import Proofs.QuicPacketBuildX86FormSites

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



variable {t : Cpu} {d : Address}

def formLog (b : Buffers) : List Event :=
  [⟨b.entry+120,4,[]⟩,
   ⟨b.entry+124,6,[]⟩]

theorem formScope (e : Loaded l a) : Scoped os.profile a.b (formLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure HeaderStart (a : Invocation os) (t : Cpu) (i : Nat) : Prop where
  active : Active a t i a.b.cursor
  bank : Installed os.profile a.b (numbered a.b (bytes a.initial.mem))
    (bytes t.mem) (kept a)
  dst : t.regs.rdi = a.b.cursor

theorem cmpEq (x y : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

theorem formBranch (e : Loaded l a) (c : Recorded a s) :
    ∃ t, Path engine os.profile a.b (formLog a.b) s t ∧
      HeaderStart a t (if a.b.space = 2 then 389 else 130) := by
  have h := c.active
  have g := e.geometry
  have eq : (BitVec.ofNat 64 a.b.space = 2) ↔ a.b.space = 2 := by
    have := g.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let v := inst120 s
  have r0 := at_inst120 e h.frame h.live h.pc
  have p1 : v.rip = a.b.entry+124 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst124 (s := v) e h.frame h.live p1
  have path : Path engine os.profile a.b (formLog a.b) s (inst124 v) := by
    simpa [observe,p1,h.pc,formLog] using r0.append r1
  have flag : Cc.e.eval v.flags = decide (a.b.space = 2) := by
    change Cc.e.eval (Flags.sub .q s.regs.rbp 2 s.flags) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact eq
  rw [inst124,flag] at path
  by_cases take : a.b.space = 2
  · have target : v.rip+6+259 = a.b.entry+389 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+389) = true :=
      (e.executable _ (g.site (d := 389) (by rw [size os];decide))).2
    simp [take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.bank,c.dst⟩
  · have target : v.rip+6 = a.b.entry+130 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.bank,c.dst⟩

end Quic.PacketBuild.X86_64

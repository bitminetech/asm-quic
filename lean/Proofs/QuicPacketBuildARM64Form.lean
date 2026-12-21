import Proofs.QuicPacketBuildRecord
import Proofs.QuicPacketBuildARM64FormSites

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}



variable {t : Arm64.State} {d : Address}

def formLog (b : Buffers) : List Event :=
  [⟨b.entry+132,4,[]⟩,
   ⟨b.entry+136,4,[]⟩]

theorem formScope (e : Loaded l a) : Scoped os.profile a.b (formLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure HeaderStart (a : Invocation os) (t : Arm64.State) (i : Nat) : Prop where
  active : Active a t i a.b.cursor
  bank : Installed os.profile a.b (numbered a.b (bytes a.initial.mem))
    (bytes t.mem) (kept a)
  sprec : reg t 26 = a.b.sprec
  dst : reg t 24 = a.b.cursor

open Arm64 (ConditionHolds AddWithCarry64)
theorem cmpEq (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

theorem formBranch (e : Loaded l a) (c : Recorded a s) :
    ∃ t, Path engine os.profile a.b (formLog a.b) s t ∧
      HeaderStart a t (if a.b.space = 2 then 392 else 140) := by
  have h := c.active
  have g := e.geometry
  have eq : (BitVec.ofNat 64 a.b.space = 2) ↔ a.b.space = 2 := by
    have := g.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let v := inst132 s
  have r0 := at_inst132 e h.frame h.live h.pc
  have p1 : v.pc = a.b.entry+136 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst136 (s := v) e h.frame h.live p1
  have path : Path engine os.profile a.b (formLog a.b) s (inst136 v) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ v.pstate = decide (a.b.space = 2) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2 = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact eq
  rw [inst136,flag] at path
  by_cases take : a.b.space = 2
  · have target : v.pc+256 = a.b.entry+392 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.bank,c.sprec,c.dst⟩
  · have target : v.pc+4 = a.b.entry+140 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.bank,c.sprec,c.dst⟩

end Quic.PacketBuild.ARM64

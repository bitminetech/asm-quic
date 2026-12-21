import Proofs.QuicConnTellRISCV64Launch
import Proofs.QuicConnTellRISCV64RoomExecute
import Proofs.QuicConnTellRISCV64ConnectSites
import Proofs.QuicConnTellRISCV64EndingSites
import Proofs.QuicConnTellRISCV64ClosingSites
import Proofs.QuicConnTellNotice

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

def roomStart (j : NoticeSite) := callOffset j.roomCall - 6

def roomSetupLog (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨address b.entry (roomStart j),fetchWidth (address b.entry (roomStart j)) (roomStart j),[]⟩,
   ⟨address b.entry (roomStart j+2),fetchWidth (address b.entry (roomStart j+2)) (roomStart j+2),[]⟩,
   ⟨address b.entry (roomStart j+4),fetchWidth (address b.entry (roomStart j+4)) (roomStart j+4),[]⟩]

theorem roomSetupScope (e : Loaded l a) (j : NoticeSite) :
    Scoped .linuxRV a.b (roomSetupLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧
      fetchWidth (address a.b.entry d) d ≤ 4 := by unfold fetchWidth;split <;> decide
  have bound : roomStart j ≤ 408 := by cases j <;> decide
  refine Scoped.cons (g.observed (d := (roomStart j)) (by change _ ≤ 536;have := (fw (roomStart j)).2;omega) (fw (roomStart j)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+2)) (by change _ ≤ 536;have := (fw (roomStart j+2)).2;omega) (fw (roomStart j+2)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (roomStart j+4)) (by change _ ≤ 536;have := (fw (roomStart j+4)).2;omega) (fw (roomStart j+4)).1 noAccess) ?_
  exact .empty

structure RoomArgs (l : Load .linuxRV) (a : Invocation) (j : NoticeSite) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset j.roomCall)
  actions : HasWord s 10 a.b.actions
  reserve : HasWord s 11 a.b.reserve
  output : HasWord s 12 (cell .linuxRV a.b (sharedOffset .linuxRV))

theorem setupRoom (e : Loaded l a) (act : Active l a s (roomStart j)) :
    ∃ t, Path engine .linuxRV a.b (roomSetupLog a.b j) s t ∧
      RoomArgs l a j t ∧ bytes a t = bytes a s ∧
      (∀ n v, HasWord s n v → xreg n ≠ .x10 → xreg n ≠ .x11 → xreg n ≠ .x12 → HasWord t n v) := by
  have p0 := act.atSite
  have dec0 : (decodeAt (roomStart j)).run s = .ok (.C_MV (r 10,r 26)) s := by
    have ctl := (e.controls _ p0.frame).2.1
    cases j
    · exact inst68 _ ctl
    · exact inst350 _ ctl
    · exact inst408 _ ctl
  obtain ⟨mv0,at1⟩ := one_add e p0 (lhs := 0) (rhs := 26) (dst := 10)
    (by cases j <;> decide +kernel) dec0 (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl act.actions rfl
  rw [show (0 : Address) + a.b.actions = a.b.actions by simp] at mv0 at1
  let u1 := regStep l.actualEntry (roomStart j) s 10 a.b.actions
  have p1 : At (a := a) l u1 (roomStart j+2) := by
    have atOff : (roomStart j) + instructionWidth (roomStart j) = (roomStart j+2) := by cases j <;> rfl
    rw [atOff] at at1
    exact at1
  have r0 := mv0.path
  have obs0 : observe (address l.actualEntry (roomStart j)) (roomStart j) s =
      ⟨address l.actualEntry (roomStart j),fetchWidth (address l.actualEntry (roomStart j)) (roomStart j),[]⟩ := by cases j <;> rfl
  rw [obs0] at r0
  change Path engine .linuxRV a.b [_] s u1 at r0
  rw [← e.located.entry] at r0
  have v1 : HasWord u1 10 a.b.actions := word_set (validReg _ (by decide)) _
  have dec1 : (decodeAt (roomStart j+2)).run u1 = .ok (.C_MV (r 11,r 19)) u1 := by
    have ctl := (e.controls _ p1.frame).2.1
    cases j
    · exact inst70 _ ctl
    · exact inst352 _ ctl
    · exact inst410 _ ctl
  obtain ⟨mv1,at2⟩ := one_add e p1 (lhs := 0) (rhs := 19) (dst := 11)
    (by cases j <;> decide +kernel) dec1 (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl (act.reserve.regKeep (by decide)) rfl
  rw [show (0 : Address) + a.b.reserve = a.b.reserve by simp] at mv1 at2
  let u2 := regStep l.actualEntry (roomStart j+2) u1 11 a.b.reserve
  have p2 : At (a := a) l u2 (roomStart j+4) := by
    have atOff : (roomStart j+2) + instructionWidth (roomStart j+2) = (roomStart j+4) := by cases j <;> rfl
    rw [atOff] at at2
    exact at2
  have r1 := mv1.path
  have obs1 : observe (address l.actualEntry (roomStart j+2)) (roomStart j+2) u1 =
      ⟨address l.actualEntry (roomStart j+2),fetchWidth (address l.actualEntry (roomStart j+2)) (roomStart j+2),[]⟩ := by cases j <;> rfl
  rw [obs1] at r1
  change Path engine .linuxRV a.b [_] u1 u2 at r1
  rw [← e.located.entry] at r1
  have v2 : HasWord u2 11 a.b.reserve := word_set (validReg _ (by decide)) _
  have dec2 : (decodeAt (roomStart j+4)).run u2 = .ok (.C_ADDI4SPN (.Cregidx 4,28)) u2 := by
    have ctl := (e.controls _ p2.frame).2.1
    cases j
    · exact inst72 _ ctl
    · exact inst354 _ ctl
    · exact inst412 _ ctl
  obtain ⟨mv2,at3⟩ := one_addi e p2 (src := 2) (dst := 12)
    (by cases j <;> decide +kernel) dec2 (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ ((act.sp.regKeep (by decide)).regKeep (by decide)) 112 rfl
  let u3 := regStep l.actualEntry (roomStart j+4) u2 12 (cell .linuxRV a.b 112)
  have p3 : At (a := a) l u3 (callOffset j.roomCall) := by
    have atOff : (roomStart j+4) + instructionWidth (roomStart j+4) = (callOffset j.roomCall) := by cases j <;> rfl
    rw [atOff] at at3
    exact at3
  have r2 := mv2.path
  have obs2 : observe (address l.actualEntry (roomStart j+4)) (roomStart j+4) u2 =
      ⟨address l.actualEntry (roomStart j+4),fetchWidth (address l.actualEntry (roomStart j+4)) (roomStart j+4),[]⟩ := by cases j <;> rfl
  rw [obs2] at r2
  change Path engine .linuxRV a.b [_] u2 u3 at r2
  rw [← e.located.entry] at r2
  have v3 : HasWord u3 12 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  have keep : ∀ n v, HasWord s n v → xreg n ≠ .x10 → xreg n ≠ .x11 → xreg n ≠ .x12 →
      HasWord u3 n v :=
    fun _ _ h t0 t1 t2 => ((h.regKeep (dst := 10) t0).regKeep (dst := 11) t1).regKeep (dst := 12) t2
  refine ⟨u3,r0.append (r1.append r2),⟨⟨p3,?_,?_,?_,?_,?_⟩,
    (v1.regKeep (by decide)).regKeep (by decide),v2.regKeep (by decide),v3⟩,rfl,keep⟩
  · exact keep _ _ act.sp (by decide) (by decide) (by decide)
  · exact keep _ _ act.arena (by decide) (by decide) (by decide)
  · exact keep _ _ act.actions (by decide) (by decide) (by decide)
  · exact keep _ _ act.reserve (by decide) (by decide) (by decide)
  · exact keep _ _ act.connection (by decide) (by decide) (by decide)

end Quic.ConnTell.RISCV64

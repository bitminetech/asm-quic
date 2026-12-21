import Proofs.QuicStreamTellRISCV64HandleSites

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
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

variable {j : HandleSite} {slots : List (Nat × Address)}

def handleStart (j : HandleSite) := callOffset j.call - 8

def handleSetupLog (b : Buffers) (j : HandleSite) : List Event :=
  [⟨address b.entry (handleStart j),fetchWidth (address b.entry (handleStart j)) (handleStart j),[]⟩,
   ⟨address b.entry (handleStart j+2),fetchWidth (address b.entry (handleStart j+2)) (handleStart j+2),[]⟩,
   ⟨address b.entry (handleStart j+4),fetchWidth (address b.entry (handleStart j+4)) (handleStart j+4),[]⟩]

theorem handleSetupScope (e : Loaded l a) (j : HandleSite) :
    Scoped .linuxRV a.b (handleSetupLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧
      fetchWidth (address a.b.entry d) d ≤ 4 := by unfold fetchWidth;split <;> decide
  have bound : handleStart j ≤ 718 := by cases j <;> decide
  refine Scoped.cons (g.observed (d := (handleStart j)) (by change _ ≤ 900;have := (fw (handleStart j)).2;omega) (fw (handleStart j)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+2)) (by change _ ≤ 900;have := (fw (handleStart j+2)).2;omega) (fw (handleStart j+2)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+4)) (by change _ ≤ 900;have := (fw (handleStart j+4)).2;omega) (fw (handleStart j+4)).1 noAccess) ?_
  exact .empty

def RecordPointer (j : HandleSite) (s : RAMMachine) (record : Address) : Prop :=
  match j with
  | .dataStream => HasWord s 23 record
  | _ => HasWord s 19 record

variable {record : Address}

structure HandleArgs (l : Load .linuxRV) (a : Invocation) (j : HandleSite) (record : Address) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset j.call)
  arena : HasWord s 10 a.b.arena
  slot : HasWord s 11 (j.slot a.b)
  output : HasWord s 12 (record+j.field)

private def slotSource : HandleSite → Nat
  | .openConn => 9
  | _ => 18

private def recordSource : HandleSite → Nat
  | .dataStream => 23
  | _ => 19

private def handleDisp : HandleSite → BitVec 12
  | .openConn => 24
  | _ => 16

theorem setupHandle (e : Loaded l a) (act : Active l a s (handleStart j))
    (ptr : RecordPointer j s record) :
    ∃ t, Path engine .linuxRV a.b (handleSetupLog a.b j) s t ∧
      HandleArgs l a j record t ∧ bytes a t = bytes a s ∧
      (∀ n v, HasWord s n v → xreg n ≠ .x10 → xreg n ≠ .x11 → xreg n ≠ .x12 → HasWord t n v) := by
  let slotReg := slotSource j
  let recordReg := recordSource j
  let field := handleDisp j
  have fieldEq : sign_extend (m := 64) field = j.field := by cases j <;> rfl
  have base : HasWord s recordReg record := by cases j <;> exact ptr
  have slot : HasWord s slotReg (j.slot a.b) := by
    cases j <;> first | exact act.connection | exact act.stream
  have p0 := act.atSite
  have dec0 : (decodeAt (handleStart j)).run s = .ok (.C_MV (r 10,r (BitVec.ofNat 5 25))) s := by
    have ctl := (e.controls _ p0.frame).2.1
    cases j
    · exact inst134 _ ctl
    · exact inst146 _ ctl
    · exact inst282 _ ctl
    · exact inst496 _ ctl
    · exact inst588 _ ctl
    · exact inst686 _ ctl
  obtain ⟨mv0,at1⟩ := one_add e p0 (lhs := 0) (rhs := 25) (dst := 10)
    (by cases j <;> decide +kernel) dec0 (.inl rfl) (.inr (validReg _ (by cases j <;> decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl act.arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv0 at1
  let u1 := regStep l.actualEntry (handleStart j) s 10 a.b.arena
  have p1 : At (a := a) l u1 (handleStart j+2) := by
    have atOff : (handleStart j) + instructionWidth (handleStart j) = (handleStart j+2) := by cases j <;> rfl
    rw [atOff] at at1
    exact at1
  have r0 := mv0.path
  have obs0 : observe (address l.actualEntry (handleStart j)) (handleStart j) s =
      ⟨address l.actualEntry (handleStart j),fetchWidth (address l.actualEntry (handleStart j)) (handleStart j),[]⟩ := by cases j <;> rfl
  rw [obs0] at r0
  change Path engine .linuxRV a.b [_] s u1 at r0
  rw [← e.located.entry] at r0
  have v1 : HasWord u1 10 a.b.arena := word_set (validReg _ (by decide)) _
  have dec1 : (decodeAt (handleStart j+2)).run u1 = .ok (.C_MV (r 11,r (BitVec.ofNat 5 slotReg))) u1 := by
    have ctl := (e.controls _ p1.frame).2.1
    cases j
    · exact inst136 _ ctl
    · exact inst148 _ ctl
    · exact inst284 _ ctl
    · exact inst498 _ ctl
    · exact inst590 _ ctl
    · exact inst688 _ ctl
  obtain ⟨mv1,at2⟩ := one_add e p1 (lhs := 0) (rhs := slotReg) (dst := 11)
    (by cases j <;> decide +kernel) dec1 (.inl rfl) (.inr (validReg _ (by cases j <;> decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl (slot.regKeep (by cases j <;> decide)) rfl
  rw [show (0 : Address) + (j.slot a.b) = (j.slot a.b) by simp] at mv1 at2
  let u2 := regStep l.actualEntry (handleStart j+2) u1 11 (j.slot a.b)
  have p2 : At (a := a) l u2 (handleStart j+4) := by
    have atOff : (handleStart j+2) + instructionWidth (handleStart j+2) = (handleStart j+4) := by cases j <;> rfl
    rw [atOff] at at2
    exact at2
  have r1 := mv1.path
  have obs1 : observe (address l.actualEntry (handleStart j+2)) (handleStart j+2) u1 =
      ⟨address l.actualEntry (handleStart j+2),fetchWidth (address l.actualEntry (handleStart j+2)) (handleStart j+2),[]⟩ := by cases j <;> rfl
  rw [obs1] at r1
  change Path engine .linuxRV a.b [_] u1 u2 at r1
  rw [← e.located.entry] at r1
  have v2 : HasWord u2 11 (j.slot a.b) := word_set (validReg _ (by decide)) _
  have dec2 : (decodeAt (handleStart j+4)).run u2 = .ok (.ITYPE (field,r (BitVec.ofNat 5 recordReg),r 12,.ADDI)) u2 := by
    have ctl := (e.controls _ p2.frame).2.2
    cases j
    · exact inst138 _ ctl
    · exact inst150 _ ctl
    · exact inst286 _ ctl
    · exact inst500 _ ctl
    · exact inst592 _ ctl
    · exact inst690 _ ctl
  obtain ⟨mv2,at3⟩ := one_addi e p2 (src := recordReg) (dst := 12)
    (by cases j <;> decide +kernel) dec2 (.inr (validReg _ (by cases j <;> decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ ((base.regKeep (by cases j <;> decide)).regKeep (by cases j <;> decide)) field rfl
  rw [fieldEq] at mv2 at3
  let u3 := regStep l.actualEntry (handleStart j+4) u2 12 (record+j.field)
  have p3 : At (a := a) l u3 (callOffset j.call) := by
    have atOff : (handleStart j+4) + instructionWidth (handleStart j+4) = (callOffset j.call) := by cases j <;> rfl
    rw [atOff] at at3
    exact at3
  have r2 := mv2.path
  have obs2 : observe (address l.actualEntry (handleStart j+4)) (handleStart j+4) u2 =
      ⟨address l.actualEntry (handleStart j+4),fetchWidth (address l.actualEntry (handleStart j+4)) (handleStart j+4),[]⟩ := by cases j <;> rfl
  rw [obs2] at r2
  change Path engine .linuxRV a.b [_] u2 u3 at r2
  rw [← e.located.entry] at r2
  have v3 : HasWord u3 12 (record+j.field) := word_set (validReg _ (by decide)) _
  have keep : ∀ n v, HasWord s n v → xreg n ≠ .x10 → xreg n ≠ .x11 → xreg n ≠ .x12 →
      HasWord u3 n v :=
    fun _ _ h t0 t1 t2 => ((h.regKeep (dst := 10) t0).regKeep (dst := 11) t1).regKeep (dst := 12) t2
  refine ⟨u3,r0.append (r1.append r2),⟨⟨p3,?_,?_,?_,?_,?_,?_⟩,
    (v1.regKeep (by decide)).regKeep (by decide),v2.regKeep (by decide),v3⟩,rfl,keep⟩
  · exact keep _ _ act.sp (by decide) (by decide) (by decide)
  · exact keep _ _ act.arena (by decide) (by decide) (by decide)
  · exact keep _ _ act.actions (by decide) (by decide) (by decide)
  · exact keep _ _ act.stream (by decide) (by decide) (by decide)
  · exact keep _ _ act.connection (by decide) (by decide) (by decide)
  · exact keep _ _ act.freed (by decide) (by decide) (by decide)

end Quic.StreamTell.RISCV64

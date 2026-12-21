import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRISCV64ActionSites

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
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

def fillStart (j : NoticeSite) := callOffset j.actionCall - 10

def fillLog (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨address b.entry (fillStart j),fetchWidth (address b.entry (fillStart j)) (fillStart j),[(.write,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry (fillStart j+2),fetchWidth (address b.entry (fillStart j+2)) (fillStart j+2),[(.write,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry (fillStart j+4),fetchWidth (address b.entry (fillStart j+4)) (fillStart j+4),[]⟩,
   ⟨address b.entry (fillStart j+6),fetchWidth (address b.entry (fillStart j+6)) (fillStart j+6),[]⟩,
   ⟨address b.entry (fillStart j+8),fetchWidth (address b.entry (fillStart j+8)) (fillStart j+8),[]⟩]

theorem fillScope (e : Loaded l a) (j : NoticeSite) : Scoped .linuxRV a.b (fillLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧
      fetchWidth (address a.b.entry d) d ≤ 4 := by unfold fetchWidth;split <;> decide
  have bound : fillStart j ≤ 670 := by cases j <;> decide
  refine Scoped.cons (g.observed (d := (fillStart j)) (by change _ ≤ 900;have := (fw (fillStart j)).2;omega) (fw (fillStart j)).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 144,8)) (show writes .linuxRV a.b (cell .linuxRV a.b 144) 8 from
      .inr (.inr (.inr (g.frameWord (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+2)) (by change _ ≤ 900;have := (fw (fillStart j+2)).2;omega) (fw (fillStart j+2)).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 152,8)) (show writes .linuxRV a.b (cell .linuxRV a.b 152) 8 from
      .inr (.inr (.inr (g.frameWord (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+4)) (by change _ ≤ 900;have := (fw (fillStart j+4)).2;omega) (fw (fillStart j+4)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+6)) (by change _ ≤ 900;have := (fw (fillStart j+6)).2;omega) (fw (fillStart j+6)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (fillStart j+8)) (by change _ ≤ 900;have := (fw (fillStart j+8)).2;omega) (fw (fillStart j+8)).1 noAccess) ?_
  exact .empty

variable {kind : Address} {n : Nat}

theorem fillMoves (e : Loaded l a) (p2 : At (a := a) l s (fillStart j+4))
    (sp2 : HasWord s 2 (a.b.fp .linuxRV)) (actions2 : HasWord s 26 a.b.actions)
    (arena : HasWord s 25 a.b.arena) (stream : HasWord s 18 a.b.stream)
    (connection : HasWord s 9 a.b.connection) (freed : HasWord s 24 a.b.freed) :
    ∃ t, Path engine .linuxRV a.b ((fillLog a.b j).drop 2) s t ∧ ActionArgs l a j t ∧
      t.mem = s.mem ∧
      ∀ k v, HasWord s k v → xreg k ≠ .x10 → xreg k ≠ .x11 → xreg k ≠ .x12 → HasWord t k v := by
  have dec2 : (decodeAt (fillStart j+4)).run s = .ok (.C_MV (r 10,r 26)) s := by
    have ctl := (e.controls _ p2.frame).2.1
    cases j
    · exact inst114 _ ctl
    · exact inst262 _ ctl
    · exact inst476 _ ctl
    · exact inst568 _ ctl
    · exact inst668 _ ctl
  obtain ⟨mv2,at3⟩ := one_add e p2 (lhs := 0) (rhs := 26) (dst := 10)
    (by cases j <;> decide +kernel) dec2 (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl actions2 rfl
  rw [show (0 : Address) + a.b.actions = a.b.actions by simp] at mv2 at3
  let u3 := regStep l.actualEntry (fillStart j+4) s 10 a.b.actions
  have p3 : At (a := a) l u3 (fillStart j+6) := by
    have atOff : (fillStart j+4) + instructionWidth (fillStart j+4) = (fillStart j+6) := by cases j <;> rfl
    rw [atOff] at at3
    exact at3
  have r2 := mv2.path
  have obs2 : observe (address l.actualEntry (fillStart j+4)) (fillStart j+4) s =
      ⟨address l.actualEntry (fillStart j+4),fetchWidth (address l.actualEntry (fillStart j+4)) (fillStart j+4),[]⟩ := by cases j <;> rfl
  rw [obs2] at r2
  change Path engine .linuxRV a.b [_] s u3 at r2
  rw [← e.located.entry] at r2
  have v3 : HasWord u3 10 a.b.actions := word_set (validReg _ (by decide)) _
  have dec3 : (decodeAt (fillStart j+6)).run u3 = .ok (.C_ADDI4SPN (.Cregidx 3,36)) u3 := by
    have ctl := (e.controls _ p3.frame).2.1
    cases j
    · exact inst116 _ ctl
    · exact inst264 _ ctl
    · exact inst478 _ ctl
    · exact inst570 _ ctl
    · exact inst670 _ ctl
  obtain ⟨mv3,at4⟩ := one_addi e p3 (src := 2) (dst := 11)
    (by cases j <;> decide +kernel) dec3 (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ (sp2.regKeep (by decide)) 144 rfl
  let u4 := regStep l.actualEntry (fillStart j+6) u3 11 (cell .linuxRV a.b 144)
  have p4 : At (a := a) l u4 (fillStart j+8) := by
    have atOff : (fillStart j+6) + instructionWidth (fillStart j+6) = (fillStart j+8) := by cases j <;> rfl
    rw [atOff] at at4
    exact at4
  have r3 := mv3.path
  have obs3 : observe (address l.actualEntry (fillStart j+6)) (fillStart j+6) u3 =
      ⟨address l.actualEntry (fillStart j+6),fetchWidth (address l.actualEntry (fillStart j+6)) (fillStart j+6),[]⟩ := by cases j <;> rfl
  rw [obs3] at r3
  change Path engine .linuxRV a.b [_] u3 u4 at r3
  rw [← e.located.entry] at r3
  have v4 : HasWord u4 11 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  have dec4 : (decodeAt (fillStart j+8)).run u4 = .ok (.C_ADDI4SPN (.Cregidx 4,40)) u4 := by
    have ctl := (e.controls _ p4.frame).2.1
    cases j
    · exact inst118 _ ctl
    · exact inst266 _ ctl
    · exact inst480 _ ctl
    · exact inst572 _ ctl
    · exact inst672 _ ctl
  obtain ⟨mv4,at5⟩ := one_addi e p4 (src := 2) (dst := 12)
    (by cases j <;> decide +kernel) dec4 (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ ((sp2.regKeep (by decide)).regKeep (by decide)) 160 rfl
  let u5 := regStep l.actualEntry (fillStart j+8) u4 12 (cell .linuxRV a.b 160)
  have p5 : At (a := a) l u5 (callOffset j.actionCall) := by
    have atOff : (fillStart j+8) + instructionWidth (fillStart j+8) = (callOffset j.actionCall) := by cases j <;> rfl
    rw [atOff] at at5
    exact at5
  have r4 := mv4.path
  have obs4 : observe (address l.actualEntry (fillStart j+8)) (fillStart j+8) u4 =
      ⟨address l.actualEntry (fillStart j+8),fetchWidth (address l.actualEntry (fillStart j+8)) (fillStart j+8),[]⟩ := by cases j <;> rfl
  rw [obs4] at r4
  change Path engine .linuxRV a.b [_] u4 u5 at r4
  rw [← e.located.entry] at r4
  have v5 : HasWord u5 12 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  have keep : ∀ n v, HasWord s n v → xreg n ≠ .x10 → xreg n ≠ .x11 → xreg n ≠ .x12 →
      HasWord u5 n v :=
    fun _ _ h t0 t1 t2 => ((h.regKeep (dst := 10) t0).regKeep (dst := 11) t1).regKeep (dst := 12) t2
  have args : ActionArgs l a j u5 := by
    refine ⟨⟨p5,?_,?_,?_,?_,?_,?_⟩,?_,?_,v5⟩
    · exact keep _ _ sp2 (by decide) (by decide) (by decide)
    · exact keep _ _ arena (by decide) (by decide) (by decide)
    · exact keep _ _ actions2 (by decide) (by decide) (by decide)
    · exact keep _ _ stream (by decide) (by decide) (by decide)
    · exact keep _ _ connection (by decide) (by decide) (by decide)
    · exact keep _ _ freed (by decide) (by decide) (by decide)
    · exact (v3.regKeep (by decide)).regKeep (by decide)
    · exact v4.regKeep (by decide)
  exact ⟨u5,r2.append (r3.append r4),args,rfl,keep⟩

theorem fillAction (e : Loaded l a) (act : Active l a s (fillStart j))
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (space : ActionSpace .linuxRV slots)
    (tag : HasWord s 10 kind)
    (len : HasWord s 11 (BitVec.ofNat 64 n)) :
    ∃ t, Path engine .linuxRV a.b (fillLog a.b j) s t ∧ ActionArgs l a j t ∧
      Installed .linuxRV a.b m (bytes a t) (argumentSlots .linuxRV kind n slots) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  have g := e.geometry
  have p0 := act.atSite
  have slot0 := wordSlot g (d := 144) (by decide) (by decide)
  have dec0 : (decodeAt (fillStart j)).run s = .ok (.C_SDSP (18,r 10)) s := by
    have ctl := (e.controls _ p0.frame).2.1
    cases j
    · exact inst110 _ ctl
    · exact inst258 _ ctl
    · exact inst472 _ ctl
    · exact inst564 _ ctl
    · exact inst664 _ ctl
  have sp0 : HasWord s 2 (a.b.fp .linuxRV) := act.sp
  obtain ⟨mv0,at1⟩ := one_store8 e p0 (base := 2) (src := 10) (by cases j <;> decide +kernel)
    dec0 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) sp0 tag 144 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry (fillStart j) s (a.physical (cell .linuxRV a.b 144)) 8
    (kind.setWidth (8*8))
  have p1 : At (a := a) l u1 (fillStart j+2) := by
    have atOff : (fillStart j) + instructionWidth (fillStart j) = fillStart j+2 := by cases j <;> rfl
    rw [atOff] at at1
    exact at1
  have r0 := mv0.path
  have obs0 : observe (address l.actualEntry (fillStart j)) (fillStart j) s =
      ⟨address l.actualEntry (fillStart j),fetchWidth (address l.actualEntry (fillStart j)) (fillStart j),
        [(.write,reg s .x2+144,8)]⟩ := by cases j <;> rfl
  rw [obs0] at r0
  change Path engine .linuxRV a.b [_] s u1 at r0
  rw [← e.located.entry,reg2 sp0] at r0
  have store0 := slot_store (off := (fillStart j)) (w := kind) (s := s) e slot0
  have slot1 := wordSlot g (d := 152) (by decide) (by decide)
  have dec1 : (decodeAt (fillStart j+2)).run u1 = .ok (.C_SDSP (19,r 11)) u1 := by
    have ctl := (e.controls _ p1.frame).2.1
    cases j
    · exact inst112 _ ctl
    · exact inst260 _ ctl
    · exact inst474 _ ctl
    · exact inst566 _ ctl
    · exact inst666 _ ctl
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.storeKeep
  obtain ⟨mv1,at2⟩ := one_store8 e p1 (base := 2) (src := 11) (by cases j <;> decide +kernel)
    dec1 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) sp1 len.storeKeep 152 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry (fillStart j+2) u1 (a.physical (cell .linuxRV a.b 152)) 8
    ((BitVec.ofNat 64 n).setWidth (8*8))
  have p2 : At (a := a) l u2 (fillStart j+4) := by
    have atOff : (fillStart j+2) + instructionWidth (fillStart j+2) = fillStart j+4 := by cases j <;> rfl
    rw [atOff] at at2
    exact at2
  have r1 := mv1.path
  have obs1 : observe (address l.actualEntry (fillStart j+2)) (fillStart j+2) u1 =
      ⟨address l.actualEntry (fillStart j+2),fetchWidth (address l.actualEntry (fillStart j+2)) (fillStart j+2),
        [(.write,reg u1 .x2+152,8)]⟩ := by cases j <;> rfl
  rw [obs1] at r1
  change Path engine .linuxRV a.b [_] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have store1 := slot_store (off := (fillStart j+2)) (w := (BitVec.ofNat 64 n)) (s := u1) e slot1
  have installed : Installed .linuxRV a.b m (bytes a u2) (argumentSlots .linuxRV kind n slots) :=
    bank.arguments g space store0 store1
  have kept : ∀ k v, HasWord s k v → HasWord u2 k v := fun _ _ h => h.storeKeep.storeKeep
  have sp2 := kept _ _ act.sp
  have actions2 := kept _ _ act.actions
  obtain ⟨u5,tail,args,mem,keep⟩ := fillMoves (j := j) e p2 sp2 actions2
    (kept _ _ act.arena) (kept _ _ act.stream) (kept _ _ act.connection) (kept _ _ act.freed)
  have trace : Path engine .linuxRV a.b (fillLog a.b j) s u5 :=
    r0.append (r1.append tail)
  have same : bytes a u5 = bytes a u2 := bytes_mem_congr mem
  rw [← same] at installed
  exact ⟨u5,trace,args,installed,
    fun v h => keep 19 v (kept 19 v h) (by decide) (by decide) (by decide),
    fun v h => keep 20 v (kept 20 v h) (by decide) (by decide) (by decide),
    fun v h => keep 21 v (kept 21 v h) (by decide) (by decide) (by decide),
    fun v h => keep 22 v (kept 22 v h) (by decide) (by decide) (by decide),
    fun v h => keep 23 v (kept 23 v h) (by decide) (by decide) (by decide)⟩

end Quic.StreamTell.RISCV64

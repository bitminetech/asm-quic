import Proofs.QuicConnTellArguments
import Proofs.QuicConnTellRISCV64PublishAction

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

variable {kind : Address} {count n : Nat}

def pickopenedLog (b : Buffers) : List Event :=
  [⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[(.read,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 114,fetchWidth (address b.entry 114) 114,[]⟩,
   ⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[]⟩]

theorem pickopenedScope (e : Loaded l a) : Scoped .linuxRV a.b (pickopenedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 108)
    (by change 108 + _ ≤ 536;have := (fw 108).2;omega) (fw 108).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by change 112 + _ ≤ 536;have := (fw 112).2;omega) (fw 112).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 160,8)) (show reads .linuxRV a.b (cell .linuxRV a.b 160) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 114)
    (by change 114 + _ ≤ 536;have := (fw 114).2;omega) (fw 114).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by change 116 + _ ≤ 536;have := (fw 116).2;omega) (fw 116).1 noAccess) ?_
  exact .empty


def pickfailedLog (b : Buffers) : List Event :=
  [⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩,
   ⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[(.read,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩,
   ⟨address b.entry 396,fetchWidth (address b.entry 396) 396,[]⟩]

theorem pickfailedScope (e : Loaded l a) : Scoped .linuxRV a.b (pickfailedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 536;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 536;have := (fw 392).2;omega) (fw 392).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 160,8)) (show reads .linuxRV a.b (cell .linuxRV a.b 160) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by change 394 + _ ≤ 536;have := (fw 394).2;omega) (fw 394).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by change 396 + _ ≤ 536;have := (fw 396).2;omega) (fw 396).1 noAccess) ?_
  exact .empty


def pickclosedLog (b : Buffers) : List Event :=
  [⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[]⟩,
   ⟨address b.entry 450,fetchWidth (address b.entry 450) 450,[(.read,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 452,fetchWidth (address b.entry 452) 452,[]⟩,
   ⟨address b.entry 454,fetchWidth (address b.entry 454) 454,[]⟩]

theorem pickclosedScope (e : Loaded l a) : Scoped .linuxRV a.b (pickclosedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 448)
    (by change 448 + _ ≤ 536;have := (fw 448).2;omega) (fw 448).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 450)
    (by change 450 + _ ≤ 536;have := (fw 450).2;omega) (fw 450).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 160,8)) (show reads .linuxRV a.b (cell .linuxRV a.b 160) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by change 452 + _ ≤ 536;have := (fw 452).2;omega) (fw 452).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 454)
    (by change 454 + _ ≤ 536;have := (fw 454).2;omega) (fw 454).1 noAccess) ?_
  exact .empty


def pickEnd : NoticeSite → Nat
  | .opened => 118
  | .failed => 398
  | .closed => 456

def pickLog (b : Buffers) : NoticeSite → List Event
  | .opened => pickopenedLog b
  | .failed => pickfailedLog b
  | .closed => pickclosedLog b

theorem pickScope (e : Loaded l a) (j : NoticeSite) : Scoped .linuxRV a.b (pickLog a.b j) := by
  cases j
  · exact pickopenedScope e
  · exact pickfailedScope e
  · exact pickclosedScope e

theorem pickRecord (e : Loaded l a) (act : Active l a s (callOffset j.actionCall + 4))
    (ok : HasWord s 10 0)
    (bank : Installed .linuxRV a.b m (bytes a s)
      ((actionOut .linuxRV,BitVec.ofNat 64 (24+count))::slots)) :
    ∃ t, Path engine .linuxRV a.b (pickLog a.b j) s t ∧
      Active l a t (pickEnd j) ∧
      HasWord t 18 (actionRecord a.b count) ∧
      Installed .linuxRV a.b m (bytes a t) slots := by
  have g := e.geometry
  have saved := bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  have slot := bank.value _ _ List.mem_cons_self
  rw [show actionOut .linuxRV = 160 by rfl] at slot
  have rd : canRead a.b (cell .linuxRV a.b 160) 8 :=
    ⟨by decide,g.cellAligned (d := 160) (by decide) (by decide),
      .inr (.inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide)))))⟩
  cases j
  · have p0 : At (a := a) l s 108 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 504) (by decide +kernel)
      (inst108 s (e.controls _ p0.frame).2.2) .ne 396 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 108 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 112 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 108,fetchWidth (address l.actualEntry 108) 108,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst112 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 112 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 114 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 112,fetchWidth (address l.actualEntry 112) 112,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst114 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 114 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 116 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 114,fetchWidth (address l.actualEntry 114) 114,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 18) (by decide +kernel)
      (inst116 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 116 u3 18 (actionRecord a.b count)
    change At (a := a) l u4 118 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 116,fetchWidth (address l.actualEntry 116) 116,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 18 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 18) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),
      keep _ _ act.connection (by decide)⟩,h4,saved⟩
  · have p0 : At (a := a) l s 390 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 504) (by decide +kernel)
      (inst390 s (e.controls _ p0.frame).2.1) .ne 114 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 390 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 392 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 390,fetchWidth (address l.actualEntry 390) 390,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst392 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 392 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 394 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 392,fetchWidth (address l.actualEntry 392) 392,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst394 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 394 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 396 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 394,fetchWidth (address l.actualEntry 394) 394,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 18) (by decide +kernel)
      (inst396 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 396 u3 18 (actionRecord a.b count)
    change At (a := a) l u4 398 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 396,fetchWidth (address l.actualEntry 396) 396,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 18 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 18) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),
      keep _ _ act.connection (by decide)⟩,h4,saved⟩
  · have p0 : At (a := a) l s 448 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 504) (by decide +kernel)
      (inst448 s (e.controls _ p0.frame).2.1) .ne 56 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 448 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 450 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 448,fetchWidth (address l.actualEntry 448) 448,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst450 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 450 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 452 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 450,fetchWidth (address l.actualEntry 450) 450,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst452 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 452 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 454 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 452,fetchWidth (address l.actualEntry 452) 452,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 18) (by decide +kernel)
      (inst454 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 454 u3 18 (actionRecord a.b count)
    change At (a := a) l u4 456 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 454,fetchWidth (address l.actualEntry 454) 454,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 18 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 18) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),
      keep _ _ act.connection (by decide)⟩,h4,saved⟩

end Quic.ConnTell.RISCV64

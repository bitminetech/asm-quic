import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRISCV64PickSites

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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def pickLog (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[]⟩,
    ⟨address b.entry 128,fetchWidth (address b.entry 128) 128,[(.read,cell .linuxRV b 160,8)]⟩,
    ⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[]⟩,
    ⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[]⟩]
  | .data => [⟨address b.entry 272,fetchWidth (address b.entry 272) 272,[]⟩,
    ⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[(.read,cell .linuxRV b 160,8)]⟩,
    ⟨address b.entry 278,fetchWidth (address b.entry 278) 278,[]⟩,
    ⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩]
  | .fin => [⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[]⟩,
    ⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[(.read,cell .linuxRV b 160,8)]⟩,
    ⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[]⟩,
    ⟨address b.entry 494,fetchWidth (address b.entry 494) 494,[]⟩]
  | .reset => [⟨address b.entry 578,fetchWidth (address b.entry 578) 578,[]⟩,
    ⟨address b.entry 582,fetchWidth (address b.entry 582) 582,[(.read,cell .linuxRV b 160,8)]⟩,
    ⟨address b.entry 584,fetchWidth (address b.entry 584) 584,[]⟩,
    ⟨address b.entry 586,fetchWidth (address b.entry 586) 586,[]⟩]
  | .ack => [⟨address b.entry 678,fetchWidth (address b.entry 678) 678,[]⟩,
    ⟨address b.entry 680,fetchWidth (address b.entry 680) 680,[(.read,cell .linuxRV b 160,8)]⟩,
    ⟨address b.entry 682,fetchWidth (address b.entry 682) 682,[]⟩,
    ⟨address b.entry 684,fetchWidth (address b.entry 684) 684,[]⟩]

theorem pickScope (e : Loaded l a) (j : NoticeSite) : Scoped .linuxRV a.b (pickLog a.b j) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (cell .linuxRV a.b 160) 8 := .inr (.inr (.inr
    (g.frameRead (by decide) (by decide))))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  cases j
  · refine Scoped.cons (g.observed (d := 124) (w := fetchWidth (address a.b.entry 124) 124)
      (by change 124+_ ≤ 900;have := (fw 124).2;omega) (fw 124).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 128) (w := fetchWidth (address a.b.entry 128) 128)
      (by change 128+_ ≤ 900;have := (fw 128).2;omega) (fw 128).1 (singleAccess (x := (.read,cell .linuxRV a.b 160,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 130) (w := fetchWidth (address a.b.entry 130) 130)
      (by change 130+_ ≤ 900;have := (fw 130).2;omega) (fw 130).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 132) (w := fetchWidth (address a.b.entry 132) 132)
      (by change 132+_ ≤ 900;have := (fw 132).2;omega) (fw 132).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 272) (w := fetchWidth (address a.b.entry 272) 272)
      (by change 272+_ ≤ 900;have := (fw 272).2;omega) (fw 272).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 276) (w := fetchWidth (address a.b.entry 276) 276)
      (by change 276+_ ≤ 900;have := (fw 276).2;omega) (fw 276).1 (singleAccess (x := (.read,cell .linuxRV a.b 160,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 278) (w := fetchWidth (address a.b.entry 278) 278)
      (by change 278+_ ≤ 900;have := (fw 278).2;omega) (fw 278).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 280) (w := fetchWidth (address a.b.entry 280) 280)
      (by change 280+_ ≤ 900;have := (fw 280).2;omega) (fw 280).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 486) (w := fetchWidth (address a.b.entry 486) 486)
      (by change 486+_ ≤ 900;have := (fw 486).2;omega) (fw 486).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 490) (w := fetchWidth (address a.b.entry 490) 490)
      (by change 490+_ ≤ 900;have := (fw 490).2;omega) (fw 490).1 (singleAccess (x := (.read,cell .linuxRV a.b 160,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 492) (w := fetchWidth (address a.b.entry 492) 492)
      (by change 492+_ ≤ 900;have := (fw 492).2;omega) (fw 492).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 494) (w := fetchWidth (address a.b.entry 494) 494)
      (by change 494+_ ≤ 900;have := (fw 494).2;omega) (fw 494).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 578) (w := fetchWidth (address a.b.entry 578) 578)
      (by change 578+_ ≤ 900;have := (fw 578).2;omega) (fw 578).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 582) (w := fetchWidth (address a.b.entry 582) 582)
      (by change 582+_ ≤ 900;have := (fw 582).2;omega) (fw 582).1 (singleAccess (x := (.read,cell .linuxRV a.b 160,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 584) (w := fetchWidth (address a.b.entry 584) 584)
      (by change 584+_ ≤ 900;have := (fw 584).2;omega) (fw 584).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 586) (w := fetchWidth (address a.b.entry 586) 586)
      (by change 586+_ ≤ 900;have := (fw 586).2;omega) (fw 586).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 678) (w := fetchWidth (address a.b.entry 678) 678)
      (by change 678+_ ≤ 900;have := (fw 678).2;omega) (fw 678).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 680) (w := fetchWidth (address a.b.entry 680) 680)
      (by change 680+_ ≤ 900;have := (fw 680).2;omega) (fw 680).1 (singleAccess (x := (.read,cell .linuxRV a.b 160,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 682) (w := fetchWidth (address a.b.entry 682) 682)
      (by change 682+_ ≤ 900;have := (fw 682).2;omega) (fw 682).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 684) (w := fetchWidth (address a.b.entry 684) 684)
      (by change 684+_ ≤ 900;have := (fw 684).2;omega) (fw 684).1 noAccess) ?_
    exact .empty

theorem pickRecord (e : Loaded l a) (act : Active l a s (callOffset j.actionCall + 4))
    (ok : HasWord s 10 0)
    (bank : Installed .linuxRV a.b m (bytes a s)
      ((actionOut .linuxRV,BitVec.ofNat 64 (24+count))::slots)) :
    ∃ t, Path engine .linuxRV a.b (pickLog a.b j) s t ∧
      Active l a t (handleStart j.handleSite) ∧
      RecordPointer j.handleSite t (actionRecord a.b count) ∧
      Installed .linuxRV a.b m (bytes a t) slots ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧ (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (j = .data → ∀ v, HasWord s 19 v → HasWord t 19 v) := by
  have g := e.geometry
  have saved := bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  have slot := bank.value _ _ List.mem_cons_self
  rw [show actionOut .linuxRV = 160 by rfl] at slot
  have rd : canRead a.b (cell .linuxRV a.b 160) 8 :=
    ⟨by decide,g.cellAligned (d := 160) (by decide) (by decide),
      .inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide))))⟩
  cases j
  · have p0 : At (a := a) l s 124 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 862) (by decide +kernel)
      (inst124 s (e.controls _ p0.frame).2.2) .ne 738 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 124 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 128 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 124,fetchWidth (address l.actualEntry 124) 124,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst128 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 128 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 130 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 128,fetchWidth (address l.actualEntry 128) 128,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst130 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 130 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 132 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 130,fetchWidth (address l.actualEntry 130) 130,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
      (inst132 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 132 u3 19 (actionRecord a.b count)
    change At (a := a) l u4 134 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 132,fetchWidth (address l.actualEntry 132) 132,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 19 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 19) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,h4,saved,
      fun _ h => keep 20 _ h (by decide),fun _ h => keep 21 _ h (by decide),
      fun _ h => keep 22 _ h (by decide),by intro bad;cases bad⟩
  · have p0 : At (a := a) l s 272 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 862) (by decide +kernel)
      (inst272 s (e.controls _ p0.frame).2.2) .ne 590 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 272 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 276 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 272,fetchWidth (address l.actualEntry 272) 272,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst276 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 276 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 278 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 276,fetchWidth (address l.actualEntry 276) 276,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst278 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 278 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 280 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 278,fetchWidth (address l.actualEntry 278) 278,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 23) (by decide +kernel)
      (inst280 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 280 u3 23 (actionRecord a.b count)
    change At (a := a) l u4 282 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 280,fetchWidth (address l.actualEntry 280) 280,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 23 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 23) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,h4,saved,
      fun _ h => keep 20 _ h (by decide),fun _ h => keep 21 _ h (by decide),
      fun _ h => keep 22 _ h (by decide),fun _ _ h => keep 19 _ h (by decide)⟩
  · have p0 : At (a := a) l s 486 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 862) (by decide +kernel)
      (inst486 s (e.controls _ p0.frame).2.2) .ne 376 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 486 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 490 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 486,fetchWidth (address l.actualEntry 486) 486,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst490 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 490 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 492 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 490,fetchWidth (address l.actualEntry 490) 490,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst492 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 492 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 494 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 492,fetchWidth (address l.actualEntry 492) 492,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
      (inst494 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 494 u3 19 (actionRecord a.b count)
    change At (a := a) l u4 496 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 494,fetchWidth (address l.actualEntry 494) 494,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 19 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 19) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,h4,saved,
      fun _ h => keep 20 _ h (by decide),fun _ h => keep 21 _ h (by decide),
      fun _ h => keep 22 _ h (by decide),by intro bad;cases bad⟩
  · have p0 : At (a := a) l s 578 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 862) (by decide +kernel)
      (inst578 s (e.controls _ p0.frame).2.2) .ne 284 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 578 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 582 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 578,fetchWidth (address l.actualEntry 578) 578,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst582 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 582 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 584 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 582,fetchWidth (address l.actualEntry 582) 582,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst584 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 584 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 586 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 584,fetchWidth (address l.actualEntry 584) 584,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
      (inst586 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 586 u3 19 (actionRecord a.b count)
    change At (a := a) l u4 588 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 586,fetchWidth (address l.actualEntry 586) 586,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 19 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 19) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,h4,saved,
      fun _ h => keep 20 _ h (by decide),fun _ h => keep 21 _ h (by decide),
      fun _ h => keep 22 _ h (by decide),by intro bad;cases bad⟩
  · have p0 : At (a := a) l s 678 := act.atSite
    have branch := one_branch e p0 (lhs := 10) (rhs := 0) (target := 862) (by decide +kernel)
      (inst678 s (e.controls _ p0.frame).2.1) .ne 184 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) ok rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
    let u1 := skipStep l.actualEntry 678 s
    obtain ⟨mv0,p1⟩ := branch
    change At (a := a) l u1 680 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 678,fetchWidth (address l.actualEntry 678) 678,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := skip_keeps act.sp (by decide) (by decide)
    have value : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = BitVec.ofNat 64 (24+count) :=
      (mappedWord (s := u1) (g.frameFit (d := 160) (by decide)) rfl).trans slot
    obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
      (inst680 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd
      (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at mv1 p2
    let u2 := regStep l.actualEntry 680 u1 10 (BitVec.ofNat 64 (24+count))
    change At (a := a) l u2 682 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 680,fetchWidth (address l.actualEntry 680) 680,
      [(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
    rw [← e.located.entry,reg2 sp1] at r1
    have h2 : HasWord u2 10 (BitVec.ofNat 64 (24+count)) := word_set (validReg _ (by decide)) _
    have list : HasWord u2 26 a.b.actions :=
      (skip_keeps act.actions (by decide) (by decide)).regKeep (by decide)
    obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 10) (rhs := 26) (dst := 10) (by decide +kernel)
      (inst682 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide)))
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 list rfl
    rw [show BitVec.ofNat 64 (24+count) + a.b.actions = actionRecord a.b count by
      rw [BitVec.add_comm];rfl] at mv2 p3
    let u3 := regStep l.actualEntry 682 u2 10 (actionRecord a.b count)
    change At (a := a) l u3 684 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 682,fetchWidth (address l.actualEntry 682) 682,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 10 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
      (inst684 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
      0 _ rfl h3 rfl
    rw [show (0 : Address) + actionRecord a.b count = actionRecord a.b count by simp] at mv3 p4
    let u4 := regStep l.actualEntry 684 u3 19 (actionRecord a.b count)
    change At (a := a) l u4 686 at p4
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 684,fetchWidth (address l.actualEntry 684) 684,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have h4 : HasWord u4 19 (actionRecord a.b count) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .PC ∧ xreg k ≠ .nextPC ∧ xreg k ≠ .x10 ∧ xreg k ≠ xreg 19) : HasWord u4 k v :=
      (((skip_keeps src ok.1 ok.2.1).regKeep (dst := 10) ok.2.2.1).regKeep (dst := 10) ok.2.2.1).regKeep ok.2.2.2
    exact ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,h4,saved,
      fun _ h => keep 20 _ h (by decide),fun _ h => keep 21 _ h (by decide),
      fun _ h => keep 22 _ h (by decide),by intro bad;cases bad⟩

end Quic.StreamTell.RISCV64

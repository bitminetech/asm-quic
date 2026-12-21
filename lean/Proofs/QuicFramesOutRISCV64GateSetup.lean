import Proofs.QuicFramesOutGateContext
import Proofs.QuicFramesOutRISCV64GateSites
import Proofs.QuicFramesOutRISCV64Invoke

noncomputable section
namespace Quic.FramesOut.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

variable {n : Nat} {m : Bytes}

structure BeforeGate (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (c : GateUse) (n : Nat) (m : Bytes) : Prop where
  active : Active l a t (callOffset (gateCall c)) n
  bank : Installed .linuxRV a.b m (bytes a t) ((192,c.need.toBitVec)::dataSlots a)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (gateSpace .linuxRV a.b)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 48)
  arg4 : HasWord t 14 (localPtr .linuxRV a.b 56)

def gateStart : GateUse → Nat
  | .crypto => 486
  | .ping => 902

def setupCryptoLog (b : Buffers) : List Event :=
  [⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[]⟩,
   ⟨address b.entry 488,fetchWidth (address b.entry 488) 488,[(.write,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[]⟩,
   ⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[]⟩,
   ⟨address b.entry 498,fetchWidth (address b.entry 498) 498,[]⟩,
   ⟨address b.entry 500,fetchWidth (address b.entry 500) 500,[]⟩]

theorem setupCrypto (e : Loaded l a) (h : Active l a s 486 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupCryptoLog a.b) s t ∧
      BeforeGate l a t .crypto n m ∧ Scoped .linuxRV a.b (setupCryptoLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 192) (by decide)
  have p0 : At (a := a) l s 486 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst486 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 486 s 5 1
  change At (a := a) l u1 488 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 486,fetchWidth (address l.actualEntry 486) 486,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 192) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst488 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 192) sp flag 192 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 488 u1 (a.physical (cell .linuxRV a.b 192)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 490 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 488,fetchWidth (address l.actualEntry 488) 488,
    [(.write,reg u1 .x2+192,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 488) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 192) (w := 1) g (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have h2 : Active l a u2 490 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.sprec.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst490 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 490 u2 10 (a.b.connection)
  change At (a := a) l u3 492 at p3
  have h3 : Active l a u3 492 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 490,fetchWidth (address l.actualEntry 490) 490,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst492 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 492 u3 11 (a.b.packet+40)
  change At (a := a) l u4 496 at p4
  have h4 : Active l a u4 496 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 492,fetchWidth (address l.actualEntry 492) 492,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst496 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.sprec rfl
  rw [show (0 : Address) + (a.b.sprec) = a.b.sprec by simp] at mv4 p5
  let u5 := regStep l.actualEntry 496 u4 12 (a.b.sprec)
  change At (a := a) l u5 498 at p5
  have h5 : Active l a u5 498 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 496,fetchWidth (address l.actualEntry 496) 496,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.sprec) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst498 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 192 rfl
  let u6 := regStep l.actualEntry 498 u5 13 (cell .linuxRV a.b 192)
  change At (a := a) l u6 500 at p6
  have h6 : Active l a u6 500 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 498,fetchWidth (address l.actualEntry 498) 498,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 192) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst500 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 200 rfl
  let u7 := regStep l.actualEntry 500 u6 14 (cell .linuxRV a.b 200)
  change At (a := a) l u7 502 at p7
  have h7 : Active l a u7 502 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 500,fetchWidth (address l.actualEntry 500) 500,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 200) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4⟩,?_⟩
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact arg0
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact arg1
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact arg3
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 486)
    (by change 486 + _ ≤ 1012;have := (fw 486).2;omega) (fw 486).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by change 488 + _ ≤ 1012;have := (fw 488).2;omega) (fw 488).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 192,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 490)
    (by change 490 + _ ≤ 1012;have := (fw 490).2;omega) (fw 490).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by change 492 + _ ≤ 1012;have := (fw 492).2;omega) (fw 492).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by change 496 + _ ≤ 1012;have := (fw 496).2;omega) (fw 496).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 498)
    (by change 498 + _ ≤ 1012;have := (fw 498).2;omega) (fw 498).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by change 500 + _ ≤ 1012;have := (fw 500).2;omega) (fw 500).1 noAccess) ?_
  exact .empty

def setupPingLog (b : Buffers) : List Event :=
  [⟨address b.entry 902,fetchWidth (address b.entry 902) 902,[]⟩,
   ⟨address b.entry 904,fetchWidth (address b.entry 904) 904,[(.write,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 906,fetchWidth (address b.entry 906) 906,[]⟩,
   ⟨address b.entry 908,fetchWidth (address b.entry 908) 908,[]⟩,
   ⟨address b.entry 912,fetchWidth (address b.entry 912) 912,[]⟩,
   ⟨address b.entry 914,fetchWidth (address b.entry 914) 914,[]⟩,
   ⟨address b.entry 916,fetchWidth (address b.entry 916) 916,[]⟩]

theorem setupPing (e : Loaded l a) (h : Active l a s 902 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupPingLog a.b) s t ∧
      BeforeGate l a t .ping n m ∧ Scoped .linuxRV a.b (setupPingLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 192) (by decide)
  have p0 : At (a := a) l s 902 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst902 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 902 s 5 0
  change At (a := a) l u1 904 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 902,fetchWidth (address l.actualEntry 902) 902,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 0 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 192) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst904 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 192) sp flag 192 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 904 u1 (a.physical (cell .linuxRV a.b 192)) 8 ((0 : Address).setWidth (8*8))
  change At (a := a) l u2 906 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 904,fetchWidth (address l.actualEntry 904) 904,
    [(.write,reg u1 .x2+192,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 904) (w := 0) (s := u1) e slot
  have pushed := bank.push (i := 192) (w := 0) g (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have h2 : Active l a u2 906 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.sprec.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst906 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 906 u2 10 (a.b.connection)
  change At (a := a) l u3 908 at p3
  have h3 : Active l a u3 908 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 906,fetchWidth (address l.actualEntry 906) 906,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst908 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 908 u3 11 (a.b.packet+40)
  change At (a := a) l u4 912 at p4
  have h4 : Active l a u4 912 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 908,fetchWidth (address l.actualEntry 908) 908,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst912 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.sprec rfl
  rw [show (0 : Address) + (a.b.sprec) = a.b.sprec by simp] at mv4 p5
  let u5 := regStep l.actualEntry 912 u4 12 (a.b.sprec)
  change At (a := a) l u5 914 at p5
  have h5 : Active l a u5 914 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 912,fetchWidth (address l.actualEntry 912) 912,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.sprec) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst914 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 192 rfl
  let u6 := regStep l.actualEntry 914 u5 13 (cell .linuxRV a.b 192)
  change At (a := a) l u6 916 at p6
  have h6 : Active l a u6 916 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 914,fetchWidth (address l.actualEntry 914) 914,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 192) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst916 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 200 rfl
  let u7 := regStep l.actualEntry 916 u6 14 (cell .linuxRV a.b 200)
  change At (a := a) l u7 918 at p7
  have h7 : Active l a u7 918 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 916,fetchWidth (address l.actualEntry 916) 916,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 200) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4⟩,?_⟩
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact arg0
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact arg1
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact arg3
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 902)
    (by change 902 + _ ≤ 1012;have := (fw 902).2;omega) (fw 902).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 904)
    (by change 904 + _ ≤ 1012;have := (fw 904).2;omega) (fw 904).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 192,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 906)
    (by change 906 + _ ≤ 1012;have := (fw 906).2;omega) (fw 906).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 908)
    (by change 908 + _ ≤ 1012;have := (fw 908).2;omega) (fw 908).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 912)
    (by change 912 + _ ≤ 1012;have := (fw 912).2;omega) (fw 912).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 914)
    (by change 914 + _ ≤ 1012;have := (fw 914).2;omega) (fw 914).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 916)
    (by change 916 + _ ≤ 1012;have := (fw 916).2;omega) (fw 916).1 noAccess) ?_
  exact .empty

def gateSetupLog (b : Buffers) : GateUse → List Event
  | .crypto => setupCryptoLog b
  | .ping => setupPingLog b

theorem gateSetup (e : Loaded l a) (c : GateUse)
    (h : Active l a s (gateStart c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (gateSetupLog a.b c) s t ∧
      BeforeGate l a t c n m ∧ Scoped .linuxRV a.b (gateSetupLog a.b c) := by
  cases c
  · exact setupCrypto e h bank
  · exact setupPing e h bank

end Quic.FramesOut.RISCV64

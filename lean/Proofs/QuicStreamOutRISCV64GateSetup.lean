import Proofs.QuicStreamOutGateContext
import Proofs.QuicStreamOutRISCV64GateSites
import Proofs.QuicStreamOutRISCV64Invoke

noncomputable section
namespace Quic.StreamOut.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

variable {n : Nat} {m : Bytes}

structure BeforeGate (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (c : Control) (n : Nat) (m : Bytes) : Prop where
  active : Active l a t (callOffset (gateCall c)) n
  bank : Installed .linuxRV a.b m (bytes a t) ((160,1)::controlSlots a)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (gateSpace .linuxRV a.b)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 48)
  arg4 : HasWord t 14 (localPtr .linuxRV a.b 56)

def setupResetLog (b : Buffers) : List Event :=
  [⟨address b.entry 110,fetchWidth (address b.entry 110) 110,[]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 114,fetchWidth (address b.entry 114) 114,[]⟩,
   ⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[]⟩,
   ⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[]⟩,
   ⟨address b.entry 122,fetchWidth (address b.entry 122) 122,[]⟩,
   ⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[]⟩]

theorem setupReset (e : Loaded l a) (h : Active l a s 110 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupResetLog a.b) s t ∧
      BeforeGate l a t .reset n m ∧ Scoped .linuxRV a.b (setupResetLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 110 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst110 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 110 s 5 1
  change At (a := a) l u1 112 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 110,fetchWidth (address l.actualEntry 110) 110,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst112 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 112 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 114 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 112,fetchWidth (address l.actualEntry 112) 112,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 112) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,saved]) mem
  have h2 : Active l a u2 114 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.stream.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.slot.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst114 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 114 u2 10 (a.b.connection)
  change At (a := a) l u3 116 at p3
  have h3 : Active l a u3 116 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 114,fetchWidth (address l.actualEntry 114) 114,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst116 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 116 u3 11 (a.b.packet+40)
  change At (a := a) l u4 120 at p4
  have h4 : Active l a u4 120 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 116,fetchWidth (address l.actualEntry 116) 116,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst120 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+16) = a.b.request+16 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 120 u4 12 (a.b.request+16)
  change At (a := a) l u5 122 at p5
  have h5 : Active l a u5 122 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 120,fetchWidth (address l.actualEntry 120) 120,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+16) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst122 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 122 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 124 at p6
  have h6 : Active l a u6 124 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 122,fetchWidth (address l.actualEntry 122) 122,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst124 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 124 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 126 at p7
  have h7 : Active l a u7 126 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 124,fetchWidth (address l.actualEntry 124) 124,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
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
  refine Scoped.cons (g.observed (d := 110)
    (by change 110 + _ ≤ 1040;have := (fw 110).2;omega) (fw 110).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by change 112 + _ ≤ 1040;have := (fw 112).2;omega) (fw 112).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 114)
    (by change 114 + _ ≤ 1040;have := (fw 114).2;omega) (fw 114).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by change 116 + _ ≤ 1040;have := (fw 116).2;omega) (fw 116).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by change 120 + _ ≤ 1040;have := (fw 120).2;omega) (fw 120).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 122)
    (by change 122 + _ ≤ 1040;have := (fw 122).2;omega) (fw 122).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by change 124 + _ ≤ 1040;have := (fw 124).2;omega) (fw 124).1 noAccess) ?_
  exact .empty

def setupStopLog (b : Buffers) : List Event :=
  [⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[]⟩,
   ⟨address b.entry 314,fetchWidth (address b.entry 314) 314,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[]⟩,
   ⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩,
   ⟨address b.entry 322,fetchWidth (address b.entry 322) 322,[]⟩,
   ⟨address b.entry 324,fetchWidth (address b.entry 324) 324,[]⟩,
   ⟨address b.entry 326,fetchWidth (address b.entry 326) 326,[]⟩]

theorem setupStop (e : Loaded l a) (h : Active l a s 312 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupStopLog a.b) s t ∧
      BeforeGate l a t .stop n m ∧ Scoped .linuxRV a.b (setupStopLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 312 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst312 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 312 s 5 1
  change At (a := a) l u1 314 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 312,fetchWidth (address l.actualEntry 312) 312,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst314 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 314 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 316 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 314,fetchWidth (address l.actualEntry 314) 314,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 314) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,saved]) mem
  have h2 : Active l a u2 316 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.stream.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.slot.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst316 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 316 u2 10 (a.b.connection)
  change At (a := a) l u3 318 at p3
  have h3 : Active l a u3 318 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 316,fetchWidth (address l.actualEntry 316) 316,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst318 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 318 u3 11 (a.b.packet+40)
  change At (a := a) l u4 322 at p4
  have h4 : Active l a u4 322 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 318,fetchWidth (address l.actualEntry 318) 318,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst322 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+16) = a.b.request+16 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 322 u4 12 (a.b.request+16)
  change At (a := a) l u5 324 at p5
  have h5 : Active l a u5 324 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 322,fetchWidth (address l.actualEntry 322) 322,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+16) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst324 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 324 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 326 at p6
  have h6 : Active l a u6 326 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 324,fetchWidth (address l.actualEntry 324) 324,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst326 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 326 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 328 at p7
  have h7 : Active l a u7 328 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 326,fetchWidth (address l.actualEntry 326) 326,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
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
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 1040;have := (fw 312).2;omega) (fw 312).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 314)
    (by change 314 + _ ≤ 1040;have := (fw 314).2;omega) (fw 314).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by change 316 + _ ≤ 1040;have := (fw 316).2;omega) (fw 316).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 318)
    (by change 318 + _ ≤ 1040;have := (fw 318).2;omega) (fw 318).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 322)
    (by change 322 + _ ≤ 1040;have := (fw 322).2;omega) (fw 322).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by change 324 + _ ≤ 1040;have := (fw 324).2;omega) (fw 324).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 326)
    (by change 326 + _ ≤ 1040;have := (fw 326).2;omega) (fw 326).1 noAccess) ?_
  exact .empty

def setupCreditLog (b : Buffers) : List Event :=
  [⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[]⟩,
   ⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 494,fetchWidth (address b.entry 494) 494,[]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[]⟩,
   ⟨address b.entry 500,fetchWidth (address b.entry 500) 500,[]⟩,
   ⟨address b.entry 502,fetchWidth (address b.entry 502) 502,[]⟩,
   ⟨address b.entry 504,fetchWidth (address b.entry 504) 504,[]⟩]

theorem setupCredit (e : Loaded l a) (h : Active l a s 490 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupCreditLog a.b) s t ∧
      BeforeGate l a t .credit n m ∧ Scoped .linuxRV a.b (setupCreditLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 490 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst490 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 490 s 5 1
  change At (a := a) l u1 492 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 490,fetchWidth (address l.actualEntry 490) 490,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst492 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 492 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 494 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 492,fetchWidth (address l.actualEntry 492) 492,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 492) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,saved]) mem
  have h2 : Active l a u2 494 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.stream.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.slot.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst494 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 494 u2 10 (a.b.connection)
  change At (a := a) l u3 496 at p3
  have h3 : Active l a u3 496 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 494,fetchWidth (address l.actualEntry 494) 494,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst496 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 496 u3 11 (a.b.packet+40)
  change At (a := a) l u4 500 at p4
  have h4 : Active l a u4 500 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 496,fetchWidth (address l.actualEntry 496) 496,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst500 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+16) = a.b.request+16 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 500 u4 12 (a.b.request+16)
  change At (a := a) l u5 502 at p5
  have h5 : Active l a u5 502 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 500,fetchWidth (address l.actualEntry 500) 500,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+16) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst502 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 502 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 504 at p6
  have h6 : Active l a u6 504 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 502,fetchWidth (address l.actualEntry 502) 502,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst504 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 504 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 506 at p7
  have h7 : Active l a u7 506 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 504,fetchWidth (address l.actualEntry 504) 504,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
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
  refine Scoped.cons (g.observed (d := 490)
    (by change 490 + _ ≤ 1040;have := (fw 490).2;omega) (fw 490).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by change 492 + _ ≤ 1040;have := (fw 492).2;omega) (fw 492).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 494)
    (by change 494 + _ ≤ 1040;have := (fw 494).2;omega) (fw 494).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by change 496 + _ ≤ 1040;have := (fw 496).2;omega) (fw 496).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by change 500 + _ ≤ 1040;have := (fw 500).2;omega) (fw 500).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 502)
    (by change 502 + _ ≤ 1040;have := (fw 502).2;omega) (fw 502).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by change 504 + _ ≤ 1040;have := (fw 504).2;omega) (fw 504).1 noAccess) ?_
  exact .empty

def gateSetupLog (b : Buffers) : Control → List Event
  | .reset => setupResetLog b
  | .stop => setupStopLog b
  | .credit => setupCreditLog b

theorem gateSetup (e : Loaded l a) (c : Control)
    (h : Active l a s (guardExit c .gate) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (gateSetupLog a.b c) s t ∧
      BeforeGate l a t c n m ∧ Scoped .linuxRV a.b (gateSetupLog a.b c) := by
  cases c
  · exact setupReset e h bank
  · exact setupStop e h bank
  · exact setupCredit e h bank

end Quic.StreamOut.RISCV64

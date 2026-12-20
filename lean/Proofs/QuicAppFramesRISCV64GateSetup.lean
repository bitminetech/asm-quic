import Proofs.QuicAppFramesGateContext
import Proofs.QuicAppFramesRISCV64GateSites
import Proofs.QuicAppFramesRISCV64Invoke

noncomputable section
namespace Quic.AppFrames.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

variable {n : Nat} {m : Bytes}

structure BeforeGate (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (c : Control) (n : Nat) (m : Bytes) : Prop where
  active : Active l a t (callOffset (gateCall c)) n
  bank : Installed .linuxRV a.b m (bytes a t) ((160,c.need.toBitVec)::controlSlots a)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (gateSpace .linuxRV a.b)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 48)
  arg4 : HasWord t 14 (localPtr .linuxRV a.b 56)
  sequence : c = .retire → HasWord t 22 a.b.q.sequence.toBitVec

def gateStart : Control → Nat
  | .done => 84
  | .response => 174
  | .retire => 280
  | .data => 398
  | .streams => 526

def setupDoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 84,fetchWidth (address b.entry 84) 84,[]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 88,fetchWidth (address b.entry 88) 88,[]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[]⟩,
   ⟨address b.entry 94,fetchWidth (address b.entry 94) 94,[]⟩,
   ⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩,
   ⟨address b.entry 98,fetchWidth (address b.entry 98) 98,[]⟩]

theorem setupDone (e : Loaded l a) (h : Active l a s 84 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupDoneLog a.b) s t ∧
      BeforeGate l a t .done n m ∧ Scoped .linuxRV a.b (setupDoneLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 84 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst84 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 84 s 5 1
  change At (a := a) l u1 86 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 84,fetchWidth (address l.actualEntry 84) 84,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst86 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 86 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 88 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 86,fetchWidth (address l.actualEntry 86) 86,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 86) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have h2 : Active l a u2 88 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst88 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 88 u2 10 (a.b.connection)
  change At (a := a) l u3 90 at p3
  have h3 : Active l a u3 90 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 88,fetchWidth (address l.actualEntry 88) 88,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst90 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 90 u3 11 (a.b.packet+40)
  change At (a := a) l u4 94 at p4
  have h4 : Active l a u4 94 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 90,fetchWidth (address l.actualEntry 90) 90,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst94 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+8) = a.b.request+8 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 94 u4 12 (a.b.request+8)
  change At (a := a) l u5 96 at p5
  have h5 : Active l a u5 96 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 94,fetchWidth (address l.actualEntry 94) 94,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+8) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst96 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 96 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 98 at p6
  have h6 : Active l a u6 98 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 96,fetchWidth (address l.actualEntry 96) 96,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst98 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 98 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 100 at p7
  have h7 : Active l a u7 100 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 98,fetchWidth (address l.actualEntry 98) 98,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4,(fun eq => nomatch eq)⟩,?_⟩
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
  refine Scoped.cons (g.observed (d := 84)
    (by change 84 + _ ≤ 774;have := (fw 84).2;omega) (fw 84).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 774;have := (fw 86).2;omega) (fw 86).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 88)
    (by change 88 + _ ≤ 774;have := (fw 88).2;omega) (fw 88).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by change 90 + _ ≤ 774;have := (fw 90).2;omega) (fw 90).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 94)
    (by change 94 + _ ≤ 774;have := (fw 94).2;omega) (fw 94).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by change 96 + _ ≤ 774;have := (fw 96).2;omega) (fw 96).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 98)
    (by change 98 + _ ≤ 774;have := (fw 98).2;omega) (fw 98).1 noAccess) ?_
  exact .empty

def setupResponseLog (b : Buffers) : List Event :=
  [⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[]⟩,
   ⟨address b.entry 176,fetchWidth (address b.entry 176) 176,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[]⟩,
   ⟨address b.entry 180,fetchWidth (address b.entry 180) 180,[]⟩,
   ⟨address b.entry 184,fetchWidth (address b.entry 184) 184,[]⟩,
   ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[]⟩,
   ⟨address b.entry 188,fetchWidth (address b.entry 188) 188,[]⟩]

theorem setupResponse (e : Loaded l a) (h : Active l a s 174 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupResponseLog a.b) s t ∧
      BeforeGate l a t .response n m ∧ Scoped .linuxRV a.b (setupResponseLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 174 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst174 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 174 s 5 0
  change At (a := a) l u1 176 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 174,fetchWidth (address l.actualEntry 174) 174,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 0 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst176 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 176 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((0 : Address).setWidth (8*8))
  change At (a := a) l u2 178 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 176,fetchWidth (address l.actualEntry 176) 176,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 176) (w := 0) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 0) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have h2 : Active l a u2 178 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst178 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 178 u2 10 (a.b.connection)
  change At (a := a) l u3 180 at p3
  have h3 : Active l a u3 180 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 178,fetchWidth (address l.actualEntry 178) 178,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst180 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 180 u3 11 (a.b.packet+40)
  change At (a := a) l u4 184 at p4
  have h4 : Active l a u4 184 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 180,fetchWidth (address l.actualEntry 180) 180,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst184 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+8) = a.b.request+8 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 184 u4 12 (a.b.request+8)
  change At (a := a) l u5 186 at p5
  have h5 : Active l a u5 186 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 184,fetchWidth (address l.actualEntry 184) 184,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+8) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst186 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 186 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 188 at p6
  have h6 : Active l a u6 188 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 186,fetchWidth (address l.actualEntry 186) 186,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst188 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 188 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 190 at p7
  have h7 : Active l a u7 190 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 188,fetchWidth (address l.actualEntry 188) 188,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4,(fun eq => nomatch eq)⟩,?_⟩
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
  refine Scoped.cons (g.observed (d := 174)
    (by change 174 + _ ≤ 774;have := (fw 174).2;omega) (fw 174).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 176)
    (by change 176 + _ ≤ 774;have := (fw 176).2;omega) (fw 176).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 774;have := (fw 178).2;omega) (fw 178).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by change 180 + _ ≤ 774;have := (fw 180).2;omega) (fw 180).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by change 184 + _ ≤ 774;have := (fw 184).2;omega) (fw 184).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 774;have := (fw 186).2;omega) (fw 186).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by change 188 + _ ≤ 774;have := (fw 188).2;omega) (fw 188).1 noAccess) ?_
  exact .empty

def setupRetireLog (b : Buffers) : List Event :=
  [⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 284,fetchWidth (address b.entry 284) 284,[]⟩,
   ⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[]⟩,
   ⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[]⟩,
   ⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[]⟩]

theorem setupRetire (e : Loaded l a) (h : Active l a s 280 n)
    (seqAt : Control.retire = .retire → HasWord s 22 a.b.q.sequence.toBitVec)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupRetireLog a.b) s t ∧
      BeforeGate l a t .retire n m ∧ Scoped .linuxRV a.b (setupRetireLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 280 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst280 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 280 s 5 1
  change At (a := a) l u1 282 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 280,fetchWidth (address l.actualEntry 280) 280,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst282 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 282 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 284 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 282,fetchWidth (address l.actualEntry 282) 282,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 282) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have h2 : Active l a u2 284 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst284 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 284 u2 10 (a.b.connection)
  change At (a := a) l u3 286 at p3
  have h3 : Active l a u3 286 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 284,fetchWidth (address l.actualEntry 284) 284,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst286 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 286 u3 11 (a.b.packet+40)
  change At (a := a) l u4 290 at p4
  have h4 : Active l a u4 290 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 286,fetchWidth (address l.actualEntry 286) 286,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst290 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+8) = a.b.request+8 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 290 u4 12 (a.b.request+8)
  change At (a := a) l u5 292 at p5
  have h5 : Active l a u5 292 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 290,fetchWidth (address l.actualEntry 290) 290,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+8) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst292 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 292 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 294 at p6
  have h6 : Active l a u6 294 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 292,fetchWidth (address l.actualEntry 292) 292,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst294 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 294 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 296 at p7
  have h7 : Active l a u7 296 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 294,fetchWidth (address l.actualEntry 294) 294,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4,?_⟩,?_⟩
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact arg0
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact arg1
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact arg3
  · intro eq
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact ((seqAt eq).regKeep (by decide)).storeKeep
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 280)
    (by change 280 + _ ≤ 774;have := (fw 280).2;omega) (fw 280).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 282)
    (by change 282 + _ ≤ 774;have := (fw 282).2;omega) (fw 282).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by change 284 + _ ≤ 774;have := (fw 284).2;omega) (fw 284).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 774;have := (fw 286).2;omega) (fw 286).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 774;have := (fw 290).2;omega) (fw 290).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by change 292 + _ ≤ 774;have := (fw 292).2;omega) (fw 292).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 774;have := (fw 294).2;omega) (fw 294).1 noAccess) ?_
  exact .empty

def setupDataLog (b : Buffers) : List Event :=
  [⟨address b.entry 398,fetchWidth (address b.entry 398) 398,[]⟩,
   ⟨address b.entry 400,fetchWidth (address b.entry 400) 400,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 402,fetchWidth (address b.entry 402) 402,[]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[]⟩,
   ⟨address b.entry 408,fetchWidth (address b.entry 408) 408,[]⟩,
   ⟨address b.entry 410,fetchWidth (address b.entry 410) 410,[]⟩,
   ⟨address b.entry 412,fetchWidth (address b.entry 412) 412,[]⟩]

theorem setupData (e : Loaded l a) (h : Active l a s 398 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupDataLog a.b) s t ∧
      BeforeGate l a t .data n m ∧ Scoped .linuxRV a.b (setupDataLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 398 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst398 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 398 s 5 1
  change At (a := a) l u1 400 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 398,fetchWidth (address l.actualEntry 398) 398,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst400 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 400 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 402 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 400,fetchWidth (address l.actualEntry 400) 400,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 400) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have h2 : Active l a u2 402 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst402 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 402 u2 10 (a.b.connection)
  change At (a := a) l u3 404 at p3
  have h3 : Active l a u3 404 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 402,fetchWidth (address l.actualEntry 402) 402,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst404 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 404 u3 11 (a.b.packet+40)
  change At (a := a) l u4 408 at p4
  have h4 : Active l a u4 408 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 404,fetchWidth (address l.actualEntry 404) 404,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst408 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+8) = a.b.request+8 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 408 u4 12 (a.b.request+8)
  change At (a := a) l u5 410 at p5
  have h5 : Active l a u5 410 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 408,fetchWidth (address l.actualEntry 408) 408,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+8) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst410 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 410 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 412 at p6
  have h6 : Active l a u6 412 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 410,fetchWidth (address l.actualEntry 410) 410,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst412 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 412 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 414 at p7
  have h7 : Active l a u7 414 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 412,fetchWidth (address l.actualEntry 412) 412,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4,(fun eq => nomatch eq)⟩,?_⟩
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
  refine Scoped.cons (g.observed (d := 398)
    (by change 398 + _ ≤ 774;have := (fw 398).2;omega) (fw 398).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by change 400 + _ ≤ 774;have := (fw 400).2;omega) (fw 400).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 402)
    (by change 402 + _ ≤ 774;have := (fw 402).2;omega) (fw 402).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 774;have := (fw 404).2;omega) (fw 404).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by change 408 + _ ≤ 774;have := (fw 408).2;omega) (fw 408).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 410)
    (by change 410 + _ ≤ 774;have := (fw 410).2;omega) (fw 410).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by change 412 + _ ≤ 774;have := (fw 412).2;omega) (fw 412).1 noAccess) ?_
  exact .empty

def setupStreamsLog (b : Buffers) : List Event :=
  [⟨address b.entry 526,fetchWidth (address b.entry 526) 526,[]⟩,
   ⟨address b.entry 528,fetchWidth (address b.entry 528) 528,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 530,fetchWidth (address b.entry 530) 530,[]⟩,
   ⟨address b.entry 532,fetchWidth (address b.entry 532) 532,[]⟩,
   ⟨address b.entry 536,fetchWidth (address b.entry 536) 536,[]⟩,
   ⟨address b.entry 538,fetchWidth (address b.entry 538) 538,[]⟩,
   ⟨address b.entry 540,fetchWidth (address b.entry 540) 540,[]⟩]

theorem setupStreams (e : Loaded l a) (h : Active l a s 526 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (setupStreamsLog a.b) s t ∧
      BeforeGate l a t .streams n m ∧ Scoped .linuxRV a.b (setupStreamsLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 160) (by decide)
  have p0 : At (a := a) l s 526 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst526 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 526 s 5 1
  change At (a := a) l u1 528 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 526,fetchWidth (address l.actualEntry 526) 526,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 160) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst528 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 160) sp flag 160 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 528 u1 (a.physical (cell .linuxRV a.b 160)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 530 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 528,fetchWidth (address l.actualEntry 528) 528,
    [(.write,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 528) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 160) (w := 1) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have h2 : Active l a u2 530 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst530 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.connection rfl
  rw [show (0 : Address) + (a.b.connection) = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 530 u2 10 (a.b.connection)
  change At (a := a) l u3 532 at p3
  have h3 : Active l a u3 532 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 530,fetchWidth (address l.actualEntry 530) 530,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 21) (dst := 11) (by decide +kernel)
    (inst532 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.packet 40 rfl
  let u4 := regStep l.actualEntry 532 u3 11 (a.b.packet+40)
  change At (a := a) l u4 536 at p4
  have h4 : Active l a u4 536 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 532,fetchWidth (address l.actualEntry 532) 532,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (a.b.packet+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 24) (dst := 12) (by decide +kernel)
    (inst536 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.space rfl
  rw [show (0 : Address) + (a.b.request+8) = a.b.request+8 by simp] at mv4 p5
  let u5 := regStep l.actualEntry 536 u4 12 (a.b.request+8)
  change At (a := a) l u5 538 at p5
  have h5 : Active l a u5 538 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 536,fetchWidth (address l.actualEntry 536) 536,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg2 : HasWord u5 12 (a.b.request+8) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 13) (by decide +kernel)
    (inst538 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 160 rfl
  let u6 := regStep l.actualEntry 538 u5 13 (cell .linuxRV a.b 160)
  change At (a := a) l u6 540 at p6
  have h6 : Active l a u6 540 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 538,fetchWidth (address l.actualEntry 538) 538,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg3 : HasWord u6 13 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 14) (by decide +kernel)
    (inst540 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 168 rfl
  let u7 := regStep l.actualEntry 540 u6 14 (cell .linuxRV a.b 168)
  change At (a := a) l u7 542 at p7
  have h7 : Active l a u7 542 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 540,fetchWidth (address l.actualEntry 540) 540,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg4 : HasWord u7 14 (cell .linuxRV a.b 168) := word_set (validReg _ (by decide)) _
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    ⟨h7,pushed,?_,?_,?_,?_,arg4,(fun eq => nomatch eq)⟩,?_⟩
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
  refine Scoped.cons (g.observed (d := 526)
    (by change 526 + _ ≤ 774;have := (fw 526).2;omega) (fw 526).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by change 528 + _ ≤ 774;have := (fw 528).2;omega) (fw 528).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 530)
    (by change 530 + _ ≤ 774;have := (fw 530).2;omega) (fw 530).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 532)
    (by change 532 + _ ≤ 774;have := (fw 532).2;omega) (fw 532).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 536)
    (by change 536 + _ ≤ 774;have := (fw 536).2;omega) (fw 536).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 538)
    (by change 538 + _ ≤ 774;have := (fw 538).2;omega) (fw 538).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 540)
    (by change 540 + _ ≤ 774;have := (fw 540).2;omega) (fw 540).1 noAccess) ?_
  exact .empty

def gateSetupLog (b : Buffers) : Control → List Event
  | .done => setupDoneLog b
  | .response => setupResponseLog b
  | .retire => setupRetireLog b
  | .data => setupDataLog b
  | .streams => setupStreamsLog b

theorem gateSetup (e : Loaded l a) (c : Control)
    (h : Active l a s (gateStart c) n)
    (seqAt : c = .retire → HasWord s 22 a.b.q.sequence.toBitVec)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (gateSetupLog a.b c) s t ∧
      BeforeGate l a t c n m ∧ Scoped .linuxRV a.b (gateSetupLog a.b c) := by
  cases c
  · exact setupDone e h bank
  · exact setupResponse e h bank
  · exact setupRetire e h seqAt bank
  · exact setupData e h bank
  · exact setupStreams e h bank

end Quic.AppFrames.RISCV64

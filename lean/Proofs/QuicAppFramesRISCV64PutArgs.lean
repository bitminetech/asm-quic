import Proofs.QuicAppFramesRISCV64PutSites
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64AfterPut

noncomputable section
namespace Quic.AppFrames.RISCV64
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

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

def fieldBegin : Field → Nat
  | .retire => 312
  | .data => 430
  | .streams => 558

def argsLog (b : Buffers) : Field → List Event
  | .retire =>
    [⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[(.read,b.connection+224,8)]⟩,
     ⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 318,fetchWidth (address b.entry 318) 318,[]⟩,
     ⟨address b.entry 320,fetchWidth (address b.entry 320) 320,[]⟩,
     ⟨address b.entry 322,fetchWidth (address b.entry 322) 322,[]⟩]
  | .data =>
    [⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[]⟩,
     ⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[(.read,b.connection+2128,8)]⟩,
     ⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 440,fetchWidth (address b.entry 440) 440,[]⟩,
     ⟨address b.entry 442,fetchWidth (address b.entry 442) 442,[]⟩,
     ⟨address b.entry 444,fetchWidth (address b.entry 444) 444,[]⟩]
  | .streams =>
    [⟨address b.entry 558,fetchWidth (address b.entry 558) 558,[]⟩,
     ⟨address b.entry 562,fetchWidth (address b.entry 562) 562,[(.read,b.connection+2168,8)]⟩,
     ⟨address b.entry 566,fetchWidth (address b.entry 566) 566,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 568,fetchWidth (address b.entry 568) 568,[]⟩,
     ⟨address b.entry 570,fetchWidth (address b.entry 570) 570,[]⟩,
     ⟨address b.entry 572,fetchWidth (address b.entry 572) 572,[]⟩]

private theorem args_retire (e : Loaded l a) (h : Active l a s 312 n)
    (pre : Prepared a m s .retire) (data : ControlData a.b m)
    (needed : Field.retire = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .retire) s t ∧
      BeforePut l a m n .retire t ∧ Scoped .linuxRV a.b (argsLog a.b .retire) := by
  have g := e.geometry
  have bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a) := pre.1
  have rd : reads .linuxRV a.b (a.b.connection+224) 8 := .inl (Field.retire.range g)
  have valid : (a.b.connection+224).toNat + 8 ≤ 2^64 := subvalid g.state (Field.retire.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 312 := h.atSite
  have ok : canRead a.b (a.b.connection+224) 8 :=
    ⟨by decide,Field.retire.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.connection+224) 8 = (Field.retire.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .retire needed)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst312 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.connection 224 rfl (a.b.connection+224) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 312 s 5 (Field.retire.number a.b.q).toBitVec
  change At (a := a) l u1 316 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 312,fetchWidth (address l.actualEntry 312) 312,
    [(.read,reg s .x9+224,8)]⟩] s u1 at r0
  have base : reg s .x9 = a.b.connection := by
    have start : s.regs.get? .x9 = some a.b.connection := h.connection
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.retire.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst316 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 316 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.retire.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 318 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 316,fetchWidth (address l.actualEntry 316) 316,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 316) (w := (Field.retire.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .retire) g (spaceForInput a) mem
  have h2 : Active l a u2 318 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst318 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 318 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 320 at p3
  have h3 : Active l a u3 320 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 318,fetchWidth (address l.actualEntry 318) 318,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst320 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 320 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 322 at p4
  have h4 : Active l a u4 322 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 320,fetchWidth (address l.actualEntry 320) 320,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst322 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 322 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 324 at p5
  have h5 : Active l a u5 324 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 322,fetchWidth (address l.actualEntry 322) 322,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4,?_⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  · intro _
    iterate 3 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    exact (pre.2 rfl).regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 774;have := (fw 312).2;omega) (fw 312).1 (singleAccess
      (x := (.read,a.b.connection+224,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by change 316 + _ ≤ 774;have := (fw 316).2;omega) (fw 316).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 318)
    (by change 318 + _ ≤ 774;have := (fw 318).2;omega) (fw 318).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by change 320 + _ ≤ 774;have := (fw 320).2;omega) (fw 320).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 322)
    (by change 322 + _ ≤ 774;have := (fw 322).2;omega) (fw 322).1 noAccess) ?_
  exact .empty

private theorem args_data (e : Loaded l a) (h0 : Active l a s 430 n)
    (pre : Prepared a m s .data) (data : ControlData a.b m)
    (needed : Field.data = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .data) s t ∧
      BeforePut l a m n .data t ∧ Scoped .linuxRV a.b (argsLog a.b .data) := by
  have g := e.geometry
  have bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a) := pre.1
  have rd : reads .linuxRV a.b (a.b.connection+2128) 8 := .inl (Field.data.range g)
  have valid : (a.b.connection+2128).toNat + 8 ≤ 2^64 := subvalid g.state (Field.data.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  obtain ⟨mv,p⟩ := one_addi e h0.atSite (src := 9) (dst := 31) (by decide +kernel)
    (inst430 s (e.controls _ h0.atSite.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h0.connection 2047 rfl
  let y := regStep l.actualEntry 430 s 31 (a.b.connection+2047)
  change At (a := a) l y 434 at p
  have h : Active l a y 434 n := h0.regNext p (by decide)
  have base31 : HasWord y 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 430,fetchWidth (address l.actualEntry 430) 430,[]⟩] s y at path
  rw [← e.located.entry] at path
  have p0 : At (a := a) l y 434 := h.atSite
  have ok : canRead a.b (a.b.connection+2128) 8 :=
    ⟨by decide,Field.data.aligned g,rd⟩
  have value : mappedBytes (mapping a y) (a.b.connection+2128) 8 = (Field.data.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .data needed)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 31) (dst := 5) (by decide +kernel)
    (inst434 y (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ base31 81 rfl (a.b.connection+2128) (by rw [BitVec.add_assoc];rfl) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 434 y 5 (Field.data.number a.b.q).toBitVec
  change At (a := a) l u1 438 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 434,fetchWidth (address l.actualEntry 434) 434,
    [(.read,reg y .x31+81,8)]⟩] y u1 at r0
  have base : reg y .x31 = a.b.connection+2047 := by
    have start : y.regs.get? .x31 = some (a.b.connection+2047) := base31
    simp [reg,start]
  rw [← e.located.entry,base,BitVec.add_assoc,show (2047 : Address)+81 = 2128 from rfl] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.data.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst438 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 438 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.data.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 440 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 438,fetchWidth (address l.actualEntry 438) 438,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 438) (w := (Field.data.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .data) g (spaceForInput a) mem
  have h2 : Active l a u2 440 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst440 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 440 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 442 at p3
  have h3 : Active l a u3 442 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 440,fetchWidth (address l.actualEntry 440) 440,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst442 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 442 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 444 at p4
  have h4 : Active l a u4 444 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 442,fetchWidth (address l.actualEntry 442) 442,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst444 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 444 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 446 at p5
  have h5 : Active l a u5 446 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 444,fetchWidth (address l.actualEntry 444) 444,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,path.append (r0.append (r1.append (r2.append (r3.append r4)))),
    ⟨h5,pushed,?_,?_,arg4,?_⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  · intro hbad;cases hbad
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 430)
    (by change 430 + _ ≤ 774;have := (fw 430).2;omega) (fw 430).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 434)
    (by change 434 + _ ≤ 774;have := (fw 434).2;omega) (fw 434).1 (singleAccess
      (x := (.read,a.b.connection+2128,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 438)
    (by change 438 + _ ≤ 774;have := (fw 438).2;omega) (fw 438).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by change 440 + _ ≤ 774;have := (fw 440).2;omega) (fw 440).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 442)
    (by change 442 + _ ≤ 774;have := (fw 442).2;omega) (fw 442).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 444)
    (by change 444 + _ ≤ 774;have := (fw 444).2;omega) (fw 444).1 noAccess) ?_
  exact .empty

private theorem args_streams (e : Loaded l a) (h0 : Active l a s 558 n)
    (pre : Prepared a m s .streams) (data : ControlData a.b m)
    (needed : Field.streams = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .streams) s t ∧
      BeforePut l a m n .streams t ∧ Scoped .linuxRV a.b (argsLog a.b .streams) := by
  have g := e.geometry
  have bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a) := pre.1
  have rd : reads .linuxRV a.b (a.b.connection+2168) 8 := .inl (Field.streams.range g)
  have valid : (a.b.connection+2168).toNat + 8 ≤ 2^64 := subvalid g.state (Field.streams.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  obtain ⟨mv,p⟩ := one_addi e h0.atSite (src := 9) (dst := 31) (by decide +kernel)
    (inst558 s (e.controls _ h0.atSite.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h0.connection 2047 rfl
  let y := regStep l.actualEntry 558 s 31 (a.b.connection+2047)
  change At (a := a) l y 562 at p
  have h : Active l a y 562 n := h0.regNext p (by decide)
  have base31 : HasWord y 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 558,fetchWidth (address l.actualEntry 558) 558,[]⟩] s y at path
  rw [← e.located.entry] at path
  have p0 : At (a := a) l y 562 := h.atSite
  have ok : canRead a.b (a.b.connection+2168) 8 :=
    ⟨by decide,Field.streams.aligned g,rd⟩
  have value : mappedBytes (mapping a y) (a.b.connection+2168) 8 = (Field.streams.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .streams needed)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 31) (dst := 5) (by decide +kernel)
    (inst562 y (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ base31 121 rfl (a.b.connection+2168) (by rw [BitVec.add_assoc];rfl) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 562 y 5 (Field.streams.number a.b.q).toBitVec
  change At (a := a) l u1 566 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 562,fetchWidth (address l.actualEntry 562) 562,
    [(.read,reg y .x31+121,8)]⟩] y u1 at r0
  have base : reg y .x31 = a.b.connection+2047 := by
    have start : y.regs.get? .x31 = some (a.b.connection+2047) := base31
    simp [reg,start]
  rw [← e.located.entry,base,BitVec.add_assoc,show (2047 : Address)+121 = 2168 from rfl] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.streams.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst566 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 566 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.streams.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 568 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 566,fetchWidth (address l.actualEntry 566) 566,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 566) (w := (Field.streams.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .streams) g (spaceForInput a) mem
  have h2 : Active l a u2 568 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst568 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 568 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 570 at p3
  have h3 : Active l a u3 570 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 568,fetchWidth (address l.actualEntry 568) 568,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst570 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 570 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 572 at p4
  have h4 : Active l a u4 572 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 570,fetchWidth (address l.actualEntry 570) 570,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst572 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 572 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 574 at p5
  have h5 : Active l a u5 574 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 572,fetchWidth (address l.actualEntry 572) 572,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,path.append (r0.append (r1.append (r2.append (r3.append r4)))),
    ⟨h5,pushed,?_,?_,arg4,?_⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  · intro hbad;cases hbad
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 558)
    (by change 558 + _ ≤ 774;have := (fw 558).2;omega) (fw 558).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 562)
    (by change 562 + _ ≤ 774;have := (fw 562).2;omega) (fw 562).1 (singleAccess
      (x := (.read,a.b.connection+2168,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 566)
    (by change 566 + _ ≤ 774;have := (fw 566).2;omega) (fw 566).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by change 568 + _ ≤ 774;have := (fw 568).2;omega) (fw 568).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 570)
    (by change 570 + _ ≤ 774;have := (fw 570).2;omega) (fw 570).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by change 572 + _ ≤ 774;have := (fw 572).2;omega) (fw 572).1 noAccess) ?_
  exact .empty

theorem prepareField (e : Loaded l a) (j : Field) (h : Active l a s (fieldBegin j) n)
    (bank : Prepared a m s j.control) (data : ControlData a.b m)
    (needed : j = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b j) s t ∧
      BeforePut l a m n j t ∧ Scoped .linuxRV a.b (argsLog a.b j) := by
  cases j
  · exact args_retire e h bank data needed
  · exact args_data e h bank data needed
  · exact args_streams e h bank data needed

end Quic.AppFrames.RISCV64

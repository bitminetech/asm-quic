import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64AfterPut

noncomputable section
namespace Quic.StreamOut.RISCV64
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

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

def fieldBegin : Field → Nat
  | .resetID => 142
  | .resetCode => 178
  | .resetFinal => 214
  | .stopID => 344
  | .stopCode => 380
  | .creditID => 522
  | .creditValue => 558

def argsLog (b : Buffers) : Field → List Event
  | .resetID =>
    [⟨address b.entry 142,fetchWidth (address b.entry 142) 142,[(.read,b.stream+32,8)]⟩,
     ⟨address b.entry 146,fetchWidth (address b.entry 146) 146,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 148,fetchWidth (address b.entry 148) 148,[]⟩,
     ⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[]⟩,
     ⟨address b.entry 152,fetchWidth (address b.entry 152) 152,[]⟩]
  | .resetCode =>
    [⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[(.read,b.stream+64,8)]⟩,
     ⟨address b.entry 182,fetchWidth (address b.entry 182) 182,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 184,fetchWidth (address b.entry 184) 184,[]⟩,
     ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[]⟩,
     ⟨address b.entry 188,fetchWidth (address b.entry 188) 188,[]⟩]
  | .resetFinal =>
    [⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[(.read,b.stream+104,8)]⟩,
     ⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 220,fetchWidth (address b.entry 220) 220,[]⟩,
     ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[]⟩,
     ⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[]⟩]
  | .stopID =>
    [⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[(.read,b.stream+32,8)]⟩,
     ⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[]⟩,
     ⟨address b.entry 352,fetchWidth (address b.entry 352) 352,[]⟩,
     ⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[]⟩]
  | .stopCode =>
    [⟨address b.entry 380,fetchWidth (address b.entry 380) 380,[(.read,b.stream+64,8)]⟩,
     ⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 386,fetchWidth (address b.entry 386) 386,[]⟩,
     ⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[]⟩,
     ⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩]
  | .creditID =>
    [⟨address b.entry 522,fetchWidth (address b.entry 522) 522,[(.read,b.stream+32,8)]⟩,
     ⟨address b.entry 526,fetchWidth (address b.entry 526) 526,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 528,fetchWidth (address b.entry 528) 528,[]⟩,
     ⟨address b.entry 530,fetchWidth (address b.entry 530) 530,[]⟩,
     ⟨address b.entry 532,fetchWidth (address b.entry 532) 532,[]⟩]
  | .creditValue =>
    [⟨address b.entry 558,fetchWidth (address b.entry 558) 558,[(.read,b.stream+336,8)]⟩,
     ⟨address b.entry 562,fetchWidth (address b.entry 562) 562,[(.write,Field.input .linuxRV b,8)]⟩,
     ⟨address b.entry 564,fetchWidth (address b.entry 564) 564,[]⟩,
     ⟨address b.entry 566,fetchWidth (address b.entry 566) 566,[]⟩,
     ⟨address b.entry 568,fetchWidth (address b.entry 568) 568,[]⟩]

private theorem args_resetID (e : Loaded l a) (h : Active l a s 142 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .resetID) s t ∧
      BeforePut l a m n .resetID t ∧ Scoped .linuxRV a.b (argsLog a.b .resetID) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+32) 8 := .inl (Field.resetID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetID.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 142 := h.atSite
  have ok : canRead a.b (a.b.stream+32) 8 :=
    ⟨by decide,Field.resetID.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+32) 8 = (Field.resetID.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .resetID)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst142 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 32 rfl (a.b.stream+32) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 142 s 5 (Field.resetID.number a.b.q).toBitVec
  change At (a := a) l u1 146 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 142,fetchWidth (address l.actualEntry 142) 142,
    [(.read,reg s .x18+32,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.resetID.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst146 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 146 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.resetID.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 148 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 146,fetchWidth (address l.actualEntry 146) 146,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 146) (w := (Field.resetID.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .resetID) g (spaceForInput a) mem
  have h2 : Active l a u2 148 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst148 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 148 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 150 at p3
  have h3 : Active l a u3 150 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 148,fetchWidth (address l.actualEntry 148) 148,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst150 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 150 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 152 at p4
  have h4 : Active l a u4 152 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 150,fetchWidth (address l.actualEntry 150) 150,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst152 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 152 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 154 at p5
  have h5 : Active l a u5 154 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 152,fetchWidth (address l.actualEntry 152) 152,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 142)
    (by change 142 + _ ≤ 1040;have := (fw 142).2;omega) (fw 142).1 (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 146)
    (by change 146 + _ ≤ 1040;have := (fw 146).2;omega) (fw 146).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by change 148 + _ ≤ 1040;have := (fw 148).2;omega) (fw 148).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 150)
    (by change 150 + _ ≤ 1040;have := (fw 150).2;omega) (fw 150).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by change 152 + _ ≤ 1040;have := (fw 152).2;omega) (fw 152).1 noAccess) ?_
  exact .empty

private theorem args_resetCode (e : Loaded l a) (h : Active l a s 178 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .resetCode) s t ∧
      BeforePut l a m n .resetCode t ∧ Scoped .linuxRV a.b (argsLog a.b .resetCode) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+64) 8 := .inl (Field.resetCode.range g)
  have valid : (a.b.stream+64).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetCode.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 178 := h.atSite
  have ok : canRead a.b (a.b.stream+64) 8 :=
    ⟨by decide,Field.resetCode.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+64) 8 = (Field.resetCode.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .resetCode)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst178 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 64 rfl (a.b.stream+64) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 178 s 5 (Field.resetCode.number a.b.q).toBitVec
  change At (a := a) l u1 182 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 178,fetchWidth (address l.actualEntry 178) 178,
    [(.read,reg s .x18+64,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.resetCode.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst182 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 182 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.resetCode.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 184 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 182,fetchWidth (address l.actualEntry 182) 182,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 182) (w := (Field.resetCode.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .resetCode) g (spaceForInput a) mem
  have h2 : Active l a u2 184 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst184 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 184 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 186 at p3
  have h3 : Active l a u3 186 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 184,fetchWidth (address l.actualEntry 184) 184,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst186 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 186 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 188 at p4
  have h4 : Active l a u4 188 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 186,fetchWidth (address l.actualEntry 186) 186,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst188 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 188 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 190 at p5
  have h5 : Active l a u5 190 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 188,fetchWidth (address l.actualEntry 188) 188,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 1040;have := (fw 178).2;omega) (fw 178).1 (singleAccess
      (x := (.read,a.b.stream+64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 182)
    (by change 182 + _ ≤ 1040;have := (fw 182).2;omega) (fw 182).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by change 184 + _ ≤ 1040;have := (fw 184).2;omega) (fw 184).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 1040;have := (fw 186).2;omega) (fw 186).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by change 188 + _ ≤ 1040;have := (fw 188).2;omega) (fw 188).1 noAccess) ?_
  exact .empty

private theorem args_resetFinal (e : Loaded l a) (h : Active l a s 214 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .resetFinal) s t ∧
      BeforePut l a m n .resetFinal t ∧ Scoped .linuxRV a.b (argsLog a.b .resetFinal) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+104) 8 := .inl (Field.resetFinal.range g)
  have valid : (a.b.stream+104).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetFinal.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 214 := h.atSite
  have ok : canRead a.b (a.b.stream+104) 8 :=
    ⟨by decide,Field.resetFinal.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+104) 8 = (Field.resetFinal.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .resetFinal)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst214 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 104 rfl (a.b.stream+104) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 214 s 5 (Field.resetFinal.number a.b.q).toBitVec
  change At (a := a) l u1 218 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 214,fetchWidth (address l.actualEntry 214) 214,
    [(.read,reg s .x18+104,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.resetFinal.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst218 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 218 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.resetFinal.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 220 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 218,fetchWidth (address l.actualEntry 218) 218,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 218) (w := (Field.resetFinal.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .resetFinal) g (spaceForInput a) mem
  have h2 : Active l a u2 220 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst220 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 220 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 222 at p3
  have h3 : Active l a u3 222 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 220,fetchWidth (address l.actualEntry 220) 220,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst222 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 222 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 224 at p4
  have h4 : Active l a u4 224 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 222,fetchWidth (address l.actualEntry 222) 222,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst224 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 224 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 226 at p5
  have h5 : Active l a u5 226 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 224,fetchWidth (address l.actualEntry 224) 224,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 1040;have := (fw 214).2;omega) (fw 214).1 (singleAccess
      (x := (.read,a.b.stream+104,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 1040;have := (fw 218).2;omega) (fw 218).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by change 220 + _ ≤ 1040;have := (fw 220).2;omega) (fw 220).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 1040;have := (fw 222).2;omega) (fw 222).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by change 224 + _ ≤ 1040;have := (fw 224).2;omega) (fw 224).1 noAccess) ?_
  exact .empty

private theorem args_stopID (e : Loaded l a) (h : Active l a s 344 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .stopID) s t ∧
      BeforePut l a m n .stopID t ∧ Scoped .linuxRV a.b (argsLog a.b .stopID) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+32) 8 := .inl (Field.stopID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.stopID.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 344 := h.atSite
  have ok : canRead a.b (a.b.stream+32) 8 :=
    ⟨by decide,Field.stopID.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+32) 8 = (Field.stopID.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .stopID)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst344 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 32 rfl (a.b.stream+32) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 344 s 5 (Field.stopID.number a.b.q).toBitVec
  change At (a := a) l u1 348 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 344,fetchWidth (address l.actualEntry 344) 344,
    [(.read,reg s .x18+32,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.stopID.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst348 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 348 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.stopID.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 350 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 348,fetchWidth (address l.actualEntry 348) 348,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 348) (w := (Field.stopID.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .stopID) g (spaceForInput a) mem
  have h2 : Active l a u2 350 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst350 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 350 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 352 at p3
  have h3 : Active l a u3 352 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 350,fetchWidth (address l.actualEntry 350) 350,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst352 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 352 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 354 at p4
  have h4 : Active l a u4 354 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 352,fetchWidth (address l.actualEntry 352) 352,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst354 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 354 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 356 at p5
  have h5 : Active l a u5 356 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 354,fetchWidth (address l.actualEntry 354) 354,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 344)
    (by change 344 + _ ≤ 1040;have := (fw 344).2;omega) (fw 344).1 (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 1040;have := (fw 348).2;omega) (fw 348).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 1040;have := (fw 350).2;omega) (fw 350).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by change 352 + _ ≤ 1040;have := (fw 352).2;omega) (fw 352).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 354)
    (by change 354 + _ ≤ 1040;have := (fw 354).2;omega) (fw 354).1 noAccess) ?_
  exact .empty

private theorem args_stopCode (e : Loaded l a) (h : Active l a s 380 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .stopCode) s t ∧
      BeforePut l a m n .stopCode t ∧ Scoped .linuxRV a.b (argsLog a.b .stopCode) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+64) 8 := .inl (Field.stopCode.range g)
  have valid : (a.b.stream+64).toNat + 8 ≤ 2^64 := subvalid g.state (Field.stopCode.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 380 := h.atSite
  have ok : canRead a.b (a.b.stream+64) 8 :=
    ⟨by decide,Field.stopCode.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+64) 8 = (Field.stopCode.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .stopCode)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst380 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 64 rfl (a.b.stream+64) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 380 s 5 (Field.stopCode.number a.b.q).toBitVec
  change At (a := a) l u1 384 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 380,fetchWidth (address l.actualEntry 380) 380,
    [(.read,reg s .x18+64,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.stopCode.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst384 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 384 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.stopCode.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 386 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 384,fetchWidth (address l.actualEntry 384) 384,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 384) (w := (Field.stopCode.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .stopCode) g (spaceForInput a) mem
  have h2 : Active l a u2 386 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst386 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 386 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 388 at p3
  have h3 : Active l a u3 388 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 386,fetchWidth (address l.actualEntry 386) 386,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst388 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 388 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 390 at p4
  have h4 : Active l a u4 390 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 388,fetchWidth (address l.actualEntry 388) 388,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst390 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 390 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 392 at p5
  have h5 : Active l a u5 392 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 390,fetchWidth (address l.actualEntry 390) 390,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 380)
    (by change 380 + _ ≤ 1040;have := (fw 380).2;omega) (fw 380).1 (singleAccess
      (x := (.read,a.b.stream+64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 1040;have := (fw 384).2;omega) (fw 384).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 386)
    (by change 386 + _ ≤ 1040;have := (fw 386).2;omega) (fw 386).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 1040;have := (fw 388).2;omega) (fw 388).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 1040;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  exact .empty

private theorem args_creditID (e : Loaded l a) (h : Active l a s 522 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .creditID) s t ∧
      BeforePut l a m n .creditID t ∧ Scoped .linuxRV a.b (argsLog a.b .creditID) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+32) 8 := .inl (Field.creditID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.creditID.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 522 := h.atSite
  have ok : canRead a.b (a.b.stream+32) 8 :=
    ⟨by decide,Field.creditID.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+32) 8 = (Field.creditID.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .creditID)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst522 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 32 rfl (a.b.stream+32) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 522 s 5 (Field.creditID.number a.b.q).toBitVec
  change At (a := a) l u1 526 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 522,fetchWidth (address l.actualEntry 522) 522,
    [(.read,reg s .x18+32,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.creditID.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst526 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 526 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.creditID.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 528 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 526,fetchWidth (address l.actualEntry 526) 526,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 526) (w := (Field.creditID.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .creditID) g (spaceForInput a) mem
  have h2 : Active l a u2 528 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst528 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 528 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 530 at p3
  have h3 : Active l a u3 530 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 528,fetchWidth (address l.actualEntry 528) 528,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst530 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 530 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 532 at p4
  have h4 : Active l a u4 532 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 530,fetchWidth (address l.actualEntry 530) 530,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst532 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 532 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 534 at p5
  have h5 : Active l a u5 534 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 532,fetchWidth (address l.actualEntry 532) 532,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 522)
    (by change 522 + _ ≤ 1040;have := (fw 522).2;omega) (fw 522).1 (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 526)
    (by change 526 + _ ≤ 1040;have := (fw 526).2;omega) (fw 526).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by change 528 + _ ≤ 1040;have := (fw 528).2;omega) (fw 528).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 530)
    (by change 530 + _ ≤ 1040;have := (fw 530).2;omega) (fw 530).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 532)
    (by change 532 + _ ≤ 1040;have := (fw 532).2;omega) (fw 532).1 noAccess) ?_
  exact .empty

private theorem args_creditValue (e : Loaded l a) (h : Active l a s 558 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b .creditValue) s t ∧
      BeforePut l a m n .creditValue t ∧ Scoped .linuxRV a.b (argsLog a.b .creditValue) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+336) 8 := .inl (Field.creditValue.range g)
  have valid : (a.b.stream+336).toNat + 8 ≤ 2^64 := subvalid g.state (Field.creditValue.range g)
  have wr : writes .linuxRV a.b (Field.input .linuxRV a.b) 8 :=
    g.cellWrite (i := bodyStart .linuxRV+0) (by decide)
  have p0 : At (a := a) l s 558 := h.atSite
  have ok : canRead a.b (a.b.stream+336) 8 :=
    ⟨by decide,Field.creditValue.aligned g,rd⟩
  have value : mappedBytes (mapping a s) (a.b.stream+336) 8 = (Field.creditValue.number a.b.q).toBitVec :=
    (mappedWord valid rfl).trans (bank.field g data .creditValue)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst558 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 336 rfl (a.b.stream+336) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 558 s 5 (Field.creditValue.number a.b.q).toBitVec
  change At (a := a) l u1 562 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 558,fetchWidth (address l.actualEntry 558) 558,
    [(.read,reg s .x18+336,8)]⟩] s u1 at r0
  have base : reg s .x18 = a.b.stream := by
    have start : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,start]
  rw [← e.located.entry,base] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 5 (Field.creditValue.number a.b.q).toBitVec := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst562 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp flag 112 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 562 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((Field.creditValue.number a.b.q).toBitVec.setWidth (8*8))
  change At (a := a) l u2 564 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 562,fetchWidth (address l.actualEntry 562) 562,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 562) (w := (Field.creditValue.number a.b.q).toBitVec) (s := u1) e slot
  have pushed := bank.stageField (j := .creditValue) g (spaceForInput a) mem
  have h2 : Active l a u2 564 n :=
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
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst564 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 112 rfl
  let u3 := regStep l.actualEntry 564 u2 10 (cell .linuxRV a.b 112)
  change At (a := a) l u3 566 at p3
  have h3 : Active l a u3 566 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 564,fetchWidth (address l.actualEntry 564) 564,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst566 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 120 rfl
  let u4 := regStep l.actualEntry 566 u3 11 (cell .linuxRV a.b 120)
  change At (a := a) l u4 568 at p4
  have h4 : Active l a u4 568 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 566,fetchWidth (address l.actualEntry 566) 566,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst568 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 128 rfl
  let u5 := regStep l.actualEntry 568 u4 12 (cell .linuxRV a.b 128)
  change At (a := a) l u5 570 at p5
  have h5 : Active l a u5 570 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 568,fetchWidth (address l.actualEntry 568) 568,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 558)
    (by change 558 + _ ≤ 1040;have := (fw 558).2;omega) (fw 558).1 (singleAccess
      (x := (.read,a.b.stream+336,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 562)
    (by change 562 + _ ≤ 1040;have := (fw 562).2;omega) (fw 562).1 (singleAccess
      (x := (.write,Field.input .linuxRV a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 564)
    (by change 564 + _ ≤ 1040;have := (fw 564).2;omega) (fw 564).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 566)
    (by change 566 + _ ≤ 1040;have := (fw 566).2;omega) (fw 566).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by change 568 + _ ≤ 1040;have := (fw 568).2;omega) (fw 568).1 noAccess) ?_
  exact .empty

theorem prepareField (e : Loaded l a) (j : Field) (h : Active l a s (fieldBegin j) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine .linuxRV a.b (argsLog a.b j) s t ∧
      BeforePut l a m n j t ∧ Scoped .linuxRV a.b (argsLog a.b j) := by
  cases j
  · exact args_resetID e h bank data
  · exact args_resetCode e h bank data
  · exact args_resetFinal e h bank data
  · exact args_stopID e h bank data
  · exact args_stopCode e h bank data
  · exact args_creditID e h bank data
  · exact args_creditValue e h bank data

end Quic.StreamOut.RISCV64

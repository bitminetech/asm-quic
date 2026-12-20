import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefLog

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

theorem writeRefHead (e : Loaded l a) (w : HeaderReady l a fit s) :
    ∃ t, Path engine .linuxRV a.b (refHeadLog a.b) s t ∧ RefHead l a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have st0 := w.staging e
  have p0 := h.pc
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst310 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u1 := regStep l.actualEntry 310 s 5 (2)
  have val0 : HasWord u1 5 (2) := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 312 s at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 310,
    fetchWidth (address l.actualEntry 310) 310,[]⟩] s u1 at r0
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    exact h.sp
  have ok1 : canWrite a.b (localPtr .linuxRV a.b 64) 1 :=
    ⟨by decide,by
      rw [localNat g (n := 1) (by decide) (by decide)]
      change ((a.b.fp .linuxRV).toNat + 176) % 1 = 0
      have := g.fp_aligned
      omega,localWrite g (by decide) (by decide)⟩
  obtain ⟨mv1,p2⟩ := one_store1 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst312 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (localPtr .linuxRV a.b 64) sp1 val0
    176 rfl rfl ok1 ok1.2.1
  have trunc1 : (2 : Address).setWidth (8*1) = (2 : BitVec 8) := by rfl
  rw [trunc1] at mv1 p2
  let u2 := storeStep l.actualEntry 312 u1 (a.physical (localPtr .linuxRV a.b 64)) 1 (2 : BitVec 8)
  have wr0 : Stored (bytes a s) (bytes a u2) (localPtr .linuxRV a.b 64) 1 2 :=
    storedPatch e (stage l.actualEntry 312 u1) (g.localValid (by decide) (by decide)) ok1 (2 : BitVec 8)
  have st1 := st0.store g wr0 (by decide) (by decide)
  change At (a := a) l u2 316 s at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 312,
    fetchWidth (address l.actualEntry 312) 312,[(.write,reg u1 .x2+176,1)]⟩] u1 u2 at r1
  rw [reg2 sp1] at r1
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h.sp
  have ok2 : canWrite a.b (localPtr .linuxRV a.b 65) 1 :=
    ⟨by decide,by
      rw [localNat g (n := 1) (by decide) (by decide)]
      change ((a.b.fp .linuxRV).toNat + 177) % 1 = 0
      have := g.fp_aligned
      omega,localWrite g (by decide) (by decide)⟩
  have fin : HasWord u2 6 (finWord (plan a.b.q fit).fin) := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact w.selectedFin
  obtain ⟨mv2,p3⟩ := one_store1 e p2 (base := 2) (src := 6) (by decide +kernel)
    (inst316 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (localPtr .linuxRV a.b 65) sp2 fin
    177 rfl rfl ok2 ok2.2.1
  have trunc2 : (finWord (plan a.b.q fit).fin : Address).setWidth (8*1) = (refValue a.b.q fit).flags := by exact refFlags _ _
  rw [trunc2] at mv2 p3
  let u3 := storeStep l.actualEntry 316 u2 (a.physical (localPtr .linuxRV a.b 65)) 1 (refValue a.b.q fit).flags
  have wr1 : Stored (bytes a u2) (bytes a u3) (localPtr .linuxRV a.b 65) 1 (refValue a.b.q fit).flags.toNat :=
    storedPatch e (stage l.actualEntry 316 u2) (g.localValid (by decide) (by decide)) ok2 (refValue a.b.q fit).flags
  have st2 := st1.store g wr1 (by decide) (by decide)
  change At (a := a) l u3 320 s at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 316,
    fetchWidth (address l.actualEntry 316) 316,[(.write,reg u2 .x2+177,1)]⟩] u2 u3 at r2
  rw [reg2 sp2] at r2
  have src3 : HasWord u3 18 a.b.stream := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact w.stream
  have ok3 : canRead a.b (a.b.stream) 4 :=
    ⟨by decide,by
      have := g.aligned a.b.stream (by simp)
      omega,.inr (.inl (includes (by change 4 ≤ 352;decide)))⟩
  have valid3 : (a.b.stream).toNat+4 ≤ 2^64 := subvalid g.slot (includes (by change 4 ≤ 352;decide))
  have get3 : mappedBytes (mapping a u3) (a.b.stream) 4 = a.b.q.generation.toBitVec :=
    (readFour a u3 _ valid3).trans (st2.generation g e.fields (fun _ ok => mappedWord ok rfl))
  obtain ⟨mv3,p4⟩ := one_load4 e p3 (src := 18) (dst := 5) (by decide +kernel)
    (inst320 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src3 0 rfl (a.b.stream) (BitVec.add_zero _) ok3
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [get3] at mv3 p4
  let u4 := regStep l.actualEntry 320 u3 5 (a.b.q.generation.toBitVec.zeroExtend 64)
  have val3 : HasWord u4 5 (a.b.q.generation.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  change At (a := a) l u4 324 s at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 320,
    fetchWidth (address l.actualEntry 320) 320,[(.read,reg u3 .x18,4)]⟩] u3 u4 at r3
  have ptr3 : reg u3 .x18 = a.b.stream := by
    change u3.regs.get? .x18 = some a.b.stream at src3
    simp [reg,src3]
  rw [ptr3] at r3
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h.sp
  have ok4 : canWrite a.b (localPtr .linuxRV a.b 66) 2 :=
    ⟨by decide,by
      rw [localNat g (n := 2) (by decide) (by decide)]
      change ((a.b.fp .linuxRV).toNat + 178) % 2 = 0
      have := g.fp_aligned
      omega,localWrite g (by decide) (by decide)⟩
  obtain ⟨mv4,p5⟩ := one_store2 e p4 (base := 2) (src := 5) (by decide +kernel)
    (inst324 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (localPtr .linuxRV a.b 66) sp4 val3
    178 rfl rfl ok4 ok4.2.1
  have trunc4 : (a.b.q.generation.toBitVec.zeroExtend 64 : Address).setWidth (8*2) = (a.b.q.generation.toBitVec.setWidth 16) := by simp
  rw [trunc4] at mv4 p5
  let u5 := storeStep l.actualEntry 324 u4 (a.physical (localPtr .linuxRV a.b 66)) 2 (a.b.q.generation.toBitVec.setWidth 16)
  have wr2 : Stored (bytes a u3) (bytes a u5) (localPtr .linuxRV a.b 66) 2 (a.b.q.generation.toBitVec.setWidth 16).toNat :=
    storedPatch e (stage l.actualEntry 324 u4) (g.localValid (by decide) (by decide)) ok4 (a.b.q.generation.toBitVec.setWidth 16)
  have st3 := st2.store g wr2 (by decide) (by decide)
  change At (a := a) l u5 328 s at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 324,
    fetchWidth (address l.actualEntry 324) 324,[(.write,reg u4 .x2+178,2)]⟩] u4 u5 at r4
  rw [reg2 sp4] at r4
  have src5 : HasWord u5 20 a.b.request := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact w.request
  have ok5 : canRead a.b (a.b.request+24) 4 :=
    ⟨by decide,by
      have := g.requestAligned (d := 24) (by decide) (by decide)
      change (a.b.request+24).toNat % 8 = 0 at this
      omega,.inr (.inr (.inl (inside_offset g.args (d := 24) (w := 4) (by change 24+4 ≤ 64;decide) (by decide))))⟩
  have valid5 : (a.b.request+24).toNat+4 ≤ 2^64 := subvalid g.args (inside_offset g.args (d := 24) (by change 24+4 ≤ 64;decide) (by decide))
  have get5 : mappedBytes (mapping a u5) (a.b.request+24) 4 = a.b.q.slot.toBitVec :=
    (readFour a u5 _ valid5).trans (st3.slot g e.fields (fun _ ok => mappedWord ok rfl))
  obtain ⟨mv5,p6⟩ := one_load4 e p5 (src := 20) (dst := 5) (by decide +kernel)
    (inst328 u5 (e.controls _ p5.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src5 24 rfl (a.b.request+24) rfl ok5
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [get5] at mv5 p6
  let u6 := regStep l.actualEntry 328 u5 5 (a.b.q.slot.toBitVec.zeroExtend 64)
  have val5 : HasWord u6 5 (a.b.q.slot.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  change At (a := a) l u6 332 s at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 328,
    fetchWidth (address l.actualEntry 328) 328,[(.read,reg u5 .x20+24,4)]⟩] u5 u6 at r5
  have ptr5 : reg u5 .x20 = a.b.request := by
    change u5.regs.get? .x20 = some a.b.request at src5
    simp [reg,src5]
  rw [ptr5] at r5
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact h.sp
  have ok6 : canWrite a.b (localPtr .linuxRV a.b 68) 4 :=
    ⟨by decide,by
      rw [localNat g (n := 4) (by decide) (by decide)]
      change ((a.b.fp .linuxRV).toNat + 180) % 4 = 0
      have := g.fp_aligned
      omega,localWrite g (by decide) (by decide)⟩
  obtain ⟨mv6,p7⟩ := one_store4 e p6 (base := 2) (src := 5) (by decide +kernel)
    (inst332 u6 (e.controls _ p6.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (localPtr .linuxRV a.b 68) sp6 val5
    180 rfl rfl ok6 ok6.2.1
  have trunc6 : (a.b.q.slot.toBitVec.zeroExtend 64 : Address).setWidth (8*4) = a.b.q.slot.toBitVec := by simp
  rw [trunc6] at mv6 p7
  let u7 := storeStep l.actualEntry 332 u6 (a.physical (localPtr .linuxRV a.b 68)) 4 a.b.q.slot.toBitVec
  have wr3 : Stored (bytes a u5) (bytes a u7) (localPtr .linuxRV a.b 68) 4 a.b.q.slot.toBitVec.toNat :=
    storedPatch e (stage l.actualEntry 332 u6) (g.localValid (by decide) (by decide)) ok6 a.b.q.slot.toBitVec
  have st4 := st3.store g wr3 (by decide) (by decide)
  change At (a := a) l u7 334 s at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 332,
    fetchWidth (address l.actualEntry 332) 332,[(.write,reg u6 .x2+180,4)]⟩] u6 u7 at r6
  rw [reg2 sp6] at r6
  have keep {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 5) :
      HasWord u7 d y := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ ne
    apply HasWord.storeKeep
    apply HasWord.regKeep _ ne
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ ne
    exact before
  rw [refHeadLog,e.located.entry]
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨p7.reset,keep h.sp (by decide),st4.keep.bank⟩,st4,⟨bytes a s,?_⟩,
    keep w.request (by decide),keep w.packet (by decide),keep w.report (by decide),
    keep w.count (by decide),keep w.total (by decide)⟩
  refine storeHeader (r := bytes a u3) (t := bytes a u5) (refValue a.b.q fit)
    (g.localValid (by decide) (by decide)) wr0 ?_ ?_ ?_
  · rw [show localPtr .linuxRV a.b 64 + 1 = localPtr .linuxRV a.b (64+1) from localPlus _ _ 64 1]
    exact wr1
  · rw [show localPtr .linuxRV a.b 64 + 2 = localPtr .linuxRV a.b (64+2) from localPlus _ _ 64 2]
    exact wr2
  · rw [show localPtr .linuxRV a.b 64 + 4 = localPtr .linuxRV a.b (64+4) from localPlus _ _ 64 4]
    exact wr3

end Quic.StreamFrame.RISCV64

import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64PairLog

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

theorem writePair (e : Loaded l a) (w : Writing l a fit s 294 (beforePair a.b.q fit)) :
    ∃ t, Path engine .linuxRV a.b (pairLog a.b fit) s t ∧ HeaderReady l a fit t := by
  have h := w.exitAt
  have g := e.geometry
  have pair := g.pairRange w.filled.reach
  have dst : HasWord s 19 (pairPtr a.b fit) := w.dest
  have read0 : canRead a.b (localPtr .linuxRV a.b 48) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inr (.inr g.pairRead.1)))⟩
  have write0 : canWrite a.b (pairPtr a.b fit) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl pair.1)⟩
  have slot0 : a.b.fp .linuxRV+160 = (localPtr .linuxRV a.b 48) := by rfl
  obtain ⟨r0,p1⟩ := one_load1 e h.pc (src := 2) (dst := 10) (by decide +kernel)
    (inst294 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 160 rfl (localPtr .linuxRV a.b 48) slot0 read0 (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at r0 p1
  let x0 := bytes a s (localPtr .linuxRV a.b 48).toNat
  let u := regStep l.actualEntry 294 s 10 (x0.toBitVec.zeroExtend 64)
  change At (a := a) l u 298 s at p1
  have value0 : HasWord u 10 (x0.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have d0 : HasWord u 19 (pairPtr a.b fit) := dst.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 10) (by decide +kernel)
    (inst298 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (pairPtr a.b fit) d0 value0 0 rfl (BitVec.add_zero _) write0 write0.2.1
  have trunc0 : (x0.toBitVec.zeroExtend 64).setWidth (8*1) = x0.toBitVec := by simp
  rw [trunc0] at r1 p2
  let v := storeStep l.actualEntry 298 u (a.physical (pairPtr a.b fit)) 1 x0.toBitVec
  change At (a := a) l v 302 s at p2
  have wrote0 : ByteWrite (bytes a s) (bytes a v) (pairPtr a.b fit) x0 :=
    byteWrite e (stage l.actualEntry 298 u) write0 x0.toBitVec
  have keep0 {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 10) :
      HasWord v d y := by
    have mid : HasWord u d y := before.regKeep ne
    exact mid.storeKeep
  have path0 := r0.path
  have path1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 294,fetchWidth (address l.actualEntry 294) 294,
    [(.read,reg s .x2+160,1)]⟩] s u at path0
  change Path engine .linuxRV a.b [⟨address l.actualEntry 298,fetchWidth (address l.actualEntry 298) 298,
    [(.write,reg u .x19,1)]⟩] u v at path1
  have dest0 : reg u .x19 = pairPtr a.b fit := by
    have eq : u.regs.get? .x19 = some (pairPtr a.b fit) := d0
    simp [reg,eq]
  rw [reg2 h.sp,slot0] at path0
  rw [dest0] at path1
  have read1 : canRead a.b (localPtr .linuxRV a.b 48+1) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inr (.inr g.pairRead.2)))⟩
  have write1 : canWrite a.b (pairPtr a.b fit+1) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl pair.2)⟩
  have slot1 : a.b.fp .linuxRV+161 = (localPtr .linuxRV a.b 48+1) := by unfold localPtr;rw [BitVec.add_assoc];rfl
  obtain ⟨r2,p3⟩ := one_load1 e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst302 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ (keep0 h.sp (by decide)) 161 rfl (localPtr .linuxRV a.b 48+1) slot1 read1 (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at r2 p3
  let x1 := bytes a v (localPtr .linuxRV a.b 48+1).toNat
  let z := regStep l.actualEntry 302 v 10 (x1.toBitVec.zeroExtend 64)
  change At (a := a) l z 306 s at p3
  have value1 : HasWord z 10 (x1.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have d1 : HasWord z 19 (pairPtr a.b fit) := (keep0 dst (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_store1 e p3 (base := 19) (src := 10) (by decide +kernel)
    (inst306 z (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (pairPtr a.b fit+1) d1 value1 1 rfl rfl write1 write1.2.1
  have trunc1 : (x1.toBitVec.zeroExtend 64).setWidth (8*1) = x1.toBitVec := by simp
  rw [trunc1] at r3 p4
  let t := storeStep l.actualEntry 306 z (a.physical (pairPtr a.b fit+1)) 1 x1.toBitVec
  change At (a := a) l t 310 s at p4
  have wrote1 : ByteWrite (bytes a v) (bytes a t) (pairPtr a.b fit+1) x1 :=
    byteWrite e (stage l.actualEntry 306 z) write1 x1.toBitVec
  have keep1 {d : Nat} {y : Address} (before : HasWord v d y) (ne : xreg d ≠ xreg 10) :
      HasWord t d y := by
    have mid : HasWord z d y := before.regKeep ne
    exact mid.storeKeep
  have path2 := r2.path
  have path3 := r3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 302,fetchWidth (address l.actualEntry 302) 302,
    [(.read,reg v .x2+161,1)]⟩] v z at path2
  change Path engine .linuxRV a.b [⟨address l.actualEntry 306,fetchWidth (address l.actualEntry 306) 306,
    [(.write,reg z .x19+1,1)]⟩] z t at path3
  have dest1 : reg z .x19 = pairPtr a.b fit := by
    have eq : z.regs.get? .x19 = some (pairPtr a.b fit) := d1
    simp [reg,eq]
  rw [reg2 (keep0 h.sp (by decide)),slot1] at path2
  rw [dest1] at path3
  have filled := w.filled.finish g wrote0 wrote1
  have keep {d : Nat} {y : Address} (before : HasWord s d y) (ne : xreg d ≠ xreg 10) :
      HasWord t d y := keep1 (keep0 before ne) ne
  rw [pairLog,e.located.entry]
  exact ⟨t,path0.append (path1.append (path2.append path3)),
    ⟨p4.reset,keep h.sp (by decide),filled.restore g⟩,filled,
    keep w.stream (by decide),keep w.request (by decide),keep w.packet (by decide),
    keep w.report (by decide),keep w.count (by decide),keep w.total (by decide),
    keep w.selectedFin (by decide)⟩

end Quic.StreamFrame.RISCV64

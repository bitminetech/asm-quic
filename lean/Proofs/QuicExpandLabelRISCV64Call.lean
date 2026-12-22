import Proofs.QuicExpandLabelLayout
import Proofs.AsmCrypto.HKDFSHA256.RISCV64ExpandSymbolicEqual

namespace Quic.ExpandLabel.RISCV64
open Quic.HkdfExtract (atByte within Stack slice plus)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Reference (hkdfBlockCount hkdfExpand)
open Crypto.Baseline (Region)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : BitVec 64} {s t u : CPU} {x y : Input}


structure Prepared (base low : Addr) (s : CPU) (x : Input) : Prop where
  stack : Stack low 1520
  staged : Staged low 1040 s.mem x
  sp : s.reg 2 = atByte low 928
  link : (s.reg 1).toNat % 2 = 0
  keyAt : s.reg 10 = atByte low 1040
  infoAt : s.reg 11 = atByte low 1096
  lenAt : s.reg 12 = atByte low 1200
  workAt : s.reg 13 = atByte low 1208
  outAt : s.reg 14 = atByte low 1416
  pc : s.pc = routineAddress base expand
  executable : RoutineGrant base expand s.mem
  keyImage : RoutineGrant base Crypto.HMACSHA256.RISCV64.key s.mem
  finishImage : RoutineGrant base finish s.mem
  sha : ShaCode (shaAddress base) s.mem
  textFree : ∀ p, expandCode base p → ¬ within low 1520 p
  read : ∀ p, within low 1504 p → s.mem.canRead p 1 = true
  write : ∀ p, within low 1504 p → s.mem.canWrite p 1 = true

theorem Prepared.call (p : Prepared base low s x) :
    ExpandCall base s (buffers low 928 1040) (Quic.ExpandLabel.key x) (info x) x.length := by
  have l : Layout low 1520 928 1040 := ⟨p.stack,by decide,by decide,by decide⟩
  have v := p.stack
  have read (i n : Nat) (fit : i+n ≤ 1504) :
      s.mem.canRead (atByte low i) n = true := by
    have h := caller_region_read s.mem (slice low i n) (v.valid (by omega) (by omega))
      (fun a ha => p.read a (v.sub (by omega) fit a ha)) 0 n (by change 0+n ≤ n;omega)
    simpa [slice] using h
  have write (i n : Nat) (fit : i+n ≤ 1504) :
      s.mem.canWrite (atByte low i) n = true := by
    have h := caller_region_write s.mem (slice low i n) (v.valid (by omega) (by omega))
      (fun a ha => p.write a (v.sub (by omega) fit a ha)) 0 n (by change 0+n ≤ n;omega)
    simpa [slice] using h
  refine ⟨?_,p.staged.data,l.valid p.textFree,?_,?_,p.link,?_,?_,?_,?_,?_,p.pc,
    p.executable,p.keyImage,p.finishImage,p.sha,
    read 1040 56 (by decide),read 1096 104 (by decide),read 1200 8 (by decide),
    read 1208 208 (by decide),write 1208 208 (by decide),read 1416 8 (by decide),
    write 1416 88 (by decide),?_,?_⟩
  · simp only [expandBuffers,p.keyAt,p.infoAt,p.lenAt,p.workAt,p.outAt,stackRegion,p.sp]
    have sp : atByte low 928 - BitVec.ofNat 64 928 = atByte low 0 := by
      simp [atByte,BitVec.add_sub_cancel]
    rw [sp]
    rfl
  · rw [p.sp,v.index (by decide)];omega
  · rw [p.sp];exact v.mod16 (by decide)
  · exact v.mod8 (i:=1040) (by decide) (by decide)
  · exact v.mod8 (i:=1096) (by decide) (by decide)
  · exact v.mod8 (i:=1200) (by decide) (by decide)
  · exact v.mod8 (i:=1208) (by decide) (by decide)
  · exact v.mod8 (i:=1416) (by decide) (by decide)
  · exact fun a h => p.read a (v.sub (i:=0) (j:=928) (by decide) (by decide) _ h)
  · exact fun a h => p.write a (v.sub (i:=0) (j:=928) (by decide) (by decide) _ h)

def invocation (p : Prepared base low s x) : ExpandInvocation base :=
  ⟨s,buffers low 928 1040,Quic.ExpandLabel.key x,info x,x.length,p.call⟩

theorem budget (h : Admitted x) :
    pairBound (Quic.ExpandLabel.key x).bytes.size (info x).bytes.size x.length ≤ 90000 := by
  have size := infoBound h
  have count := (limits h).2.2
  have bound : expandBlockBound (info x).bytes.size ≤ 43800 := by
    have all : ∀ j : Fin 75, expandBlockBound j.val ≤ 43800 := by decide +kernel
    exact all ⟨(info x).bytes.size, by omega⟩
  have loops := Nat.mul_le_mul count bound
  rw [pairBound,startBound,keySize h]
  have cap : keyStepBound 32 = 81 := by decide
  omega

end Quic.ExpandLabel.RISCV64

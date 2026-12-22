import Proofs.QuicHkdfExtractStack
import Proofs.QuicHkdfExtractRISCV64Serial

namespace Quic.InitialDerive.RISCV64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.RISCV64
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : CPU}

structure Area (base low dst : BitVec 64) : Prop where
  stack : Stack low 1328
  outputEnd : (Region.mk dst 32).Valid
  aligned : dst.toNat % 8 = 0
  position : dst = atByte low 1120
  shaEnd : (callerImage (shaAddress base)).Valid
  shaFree : ∀ p, (callerImage (shaAddress base)).Contains p → ¬ within low 1328 p ∧ ¬ within dst 32 p

structure AccessOK (low dst : BitVec 64) (m : Arm64.Memory) : Prop where
  read : ∀ p, within low 1312 p → m.canRead p 1 = true
  write : ∀ p, within low 1312 p → m.canWrite p 1 = true
  output : ∀ p, within dst 32 p → m.canWrite p 1 = true

structure HmacArgs (low dst : BitVec 64) (s : CPU) : Prop where
  sp : (s.reg 2#5) = atByte low 896
  salt : (s.reg 10#5) = atByte low 1024
  ikm : (s.reg 11#5) = atByte low 1072
  scratch : (s.reg 12#5) = atByte low 1184
  output : (s.reg 13#5) = dst

theorem HmacArgs.workspace (h : HmacArgs low dst s) : entryWorkspace s = slice low 0 896 := by
  simp [entryWorkspace,stackRegion,h.sp,slice,atByte,BitVec.add_sub_cancel]

theorem HmacArgs.key (h : HmacArgs low dst s) : entryKeyInput s 48 = slice low 1024 48 := by
  rw [entryKeyInput,h.salt];rfl

theorem HmacArgs.msg (h : HmacArgs low dst s) : entryMessageInput s 48 = slice low 1072 48 := by
  rw [entryMessageInput,h.ikm];rfl

theorem HmacArgs.buf (h : HmacArgs low dst s) : entryScratch s 128 = slice low 1184 128 := by
  rw [entryScratch,h.scratch];rfl

theorem HmacArgs.mac (h : HmacArgs low dst s) : entryMac s = ⟨dst,32⟩ := by
  rw [entryMac,h.output]

end Quic.InitialDerive.RISCV64.Extract

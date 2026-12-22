import Proofs.QuicHkdfExtractStack
import Proofs.QuicHkdfExtractARM64Path

namespace Quic.HkdfExtract.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : Arm64.State}

structure Area (base low dst : BitVec 64) : Prop where
  stack : Stack low 1200
  outputEnd : (Region.mk dst 32).Valid
  aligned : dst.toNat % 8 = 0
  separate : ∀ p, within low 1200 p → ¬ within dst 32 p
  shaEnd : (callerImage (shaAddress base)).Valid
  shaFree : ∀ p, (callerImage (shaAddress base)).Contains p → ¬ within low 1200 p ∧ ¬ within dst 32 p

structure AccessOK (low dst : BitVec 64) (m : Arm64.Memory) : Prop where
  read : ∀ p, within low 1088 p → m.canRead p 1 = true
  write : ∀ p, within low 1088 p → m.canWrite p 1 = true
  output : ∀ p, within dst 32 p → m.canWrite p 1 = true

structure HmacArgs (low dst : BitVec 64) (s : Arm64.State) : Prop where
  sp : s.sp = atByte low 800
  salt : (s.readReg64 .x0) = atByte low 816
  ikm : (s.readReg64 .x1) = atByte low 872
  scratch : (s.readReg64 .x2) = atByte low 928
  output : (s.readReg64 .x3) = dst

theorem HmacArgs.workspace (h : HmacArgs low dst s) : entryWorkspace s = slice low 0 800 := by
  simp [entryWorkspace,stackRegion,h.sp,slice,atByte,BitVec.add_sub_cancel]

theorem HmacArgs.key (h : HmacArgs low dst s) : entryKeyInput s 56 = slice low 816 56 := by
  rw [entryKeyInput,h.salt];rfl

theorem HmacArgs.msg (h : HmacArgs low dst s) : entryMessage s 56 = slice low 872 56 := by
  rw [entryMessage,h.ikm];rfl

theorem HmacArgs.buf (h : HmacArgs low dst s) : entryScratch s 160 = slice low 928 160 := by
  rw [entryScratch,h.scratch];rfl

theorem HmacArgs.mac (h : HmacArgs low dst s) : entryMac s = ⟨dst,32⟩ := by
  rw [entryMac,h.output]

end Quic.HkdfExtract.ARM64

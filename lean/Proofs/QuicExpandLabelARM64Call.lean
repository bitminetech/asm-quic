import Proofs.QuicExpandLabelLayout
import Proofs.QuicHkdfExtractARM64Path
import Proofs.AsmCrypto.HKDFSHA256.ARM64ExpandEqual

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract (atByte within Stack slice plus)
open Quic.HkdfExtract.ARM64 (Run path)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList regionSlice)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Reference (hkdfBlockCount hkdfExpand)
open Crypto.Baseline (Region)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : BitVec 64} {s t u : Arm64.State} {x y : Input}


structure Prepared (base low : Addr) (s : Arm64.State) (x : Input) : Prop where
  stack : Stack low 1408
  staged : Staged low 832 s.mem x
  sp : s.sp = atByte low 832
  keyAt : s.readReg64 .x0 = atByte low 832
  infoAt : s.readReg64 .x1 = atByte low 888
  lenAt : s.readReg64 .x2 = atByte low 992
  workAt : s.readReg64 .x3 = atByte low 1000
  outAt : s.readReg64 .x4 = atByte low 1208
  pc : s.pc = routineAddress base expand
  live : s.status = .Running
  executable : (expandProgram base).CodeLoaded s.mem
  keyImage : (programAt Crypto.HMACSHA256.ARM64.key (routineAddress base Crypto.HMACSHA256.ARM64.key)).CodeLoaded s.mem
  finishImage : (programAt finish (routineAddress base finish)).CodeLoaded s.mem
  sha : (program (shaAddress base)).CodeLoaded s.mem
  shaValid : (callerImage (shaAddress base)).Valid
  textFree : ∀ p, expandCode base p → ¬ within low 1408 p
  read : ∀ p, within low 1296 p → s.mem.canRead p 1 = true
  write : ∀ p, within low 1296 p → s.mem.canWrite p 1 = true

theorem Prepared.call (p : Prepared base low s x) :
    ExpandCall base s (buffers low 832 832) (Quic.ExpandLabel.key x) (info x) x.length := by
  have l : Layout low 1408 832 832 := ⟨p.stack,by decide,by decide,by decide⟩
  have v := p.stack
  refine ⟨?_,p.staged.data,l.valid p.textFree,?_,?_,?_,?_,?_,?_,?_,p.pc,p.live,
    p.executable,p.keyImage,p.finishImage,p.sha,p.shaValid,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [expandBuffers,p.keyAt,p.infoAt,p.lenAt,p.workAt,p.outAt,stackRegion,p.sp]
    have sp : atByte low 832 - BitVec.ofNat 64 832 = atByte low 0 := by
      simp [atByte,BitVec.add_sub_cancel]
    rw [sp]
    rfl
  · rw [p.sp,v.index (by decide)];omega
  · rw [p.sp];exact v.mod16 (by decide)
  · exact v.mod8 (i:=832) (by decide) (by decide)
  · exact v.mod8 (i:=888) (by decide) (by decide)
  · exact v.mod8 (i:=992) (by decide) (by decide)
  · exact v.mod8 (i:=1000) (by decide) (by decide)
  · exact v.mod8 (i:=1208) (by decide) (by decide)
  · exact fun a h => p.read a (v.sub (i:=832) (j:=56) (by decide) (by decide) _ h)
  · exact fun a h => p.read a (v.sub (i:=888) (j:=104) (by decide) (by decide) _ h)
  · exact fun a h => p.read a (v.sub (i:=992) (j:=8) (by decide) (by decide) _ h)
  · exact fun a h => p.read a (v.sub (i:=1000) (j:=208) (by decide) (by decide) _ h)
  · exact fun a h => p.write a (v.sub (i:=1000) (j:=208) (by decide) (by decide) _ h)
  · have grant := caller_region_read s.mem (slice low 1208 88) (v.valid (by decide) (by decide))
      (fun a h => p.read a (v.sub (by decide) (by decide) a h)) 0 8 (by change 0+8 ≤ 88;decide)
    simpa using grant
  · exact fun a h => p.write a (v.sub (i:=1208) (j:=88) (by decide) (by decide) _ h)
  · exact fun a h => p.read a (v.sub (i:=0) (j:=832) (by decide) (by decide) _ h)
  · exact fun a h => p.write a (v.sub (i:=0) (j:=832) (by decide) (by decide) _ h)

def invocation (p : Prepared base low s x) : ExpandInvocation base :=
  ⟨s,buffers low 832 832,Quic.ExpandLabel.key x,info x,x.length,p.call⟩

theorem budget (h : Admitted x) :
    pairBound (Quic.ExpandLabel.key x).bytes.size (info x).bytes.size x.length ≤ 48294 := by
  have size := infoBound h
  have count := (limits h).2.2
  have bound : expandBlockBound (info x).bytes.size ≤ expandBlockBound 74 := by
    unfold expandBlockBound finishStepBound shaStepBound
    omega
  have loops := Nat.mul_le_mul count bound
  rw [pairBound,startBound,keySize h]
  have cap : 128 + keyStepBound 32 + 16 * 74 + 2 * expandBlockBound 74 + 32 = 48294 := by decide
  omega

end Quic.ExpandLabel.ARM64

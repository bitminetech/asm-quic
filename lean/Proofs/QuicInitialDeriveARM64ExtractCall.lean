import Proofs.QuicInitialDeriveARM64ExtractPrepare

namespace Quic.InitialDerive.ARM64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : Arm64.State}
variable {salt ikm : List UInt8}

namespace Prepared

variable (p : Prepared base low dst s salt ikm)
include p

theorem hmac : EntryCall base (extractCallee base s) (block salt) (block ikm) 48 48 128 := by
  have h := p.args
  have grants := resources p.area h p.childAccess
  refine ⟨layout p.first, layout p.second, Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, grants, p.childCode, rfl, p.live⟩
  · change 48 < 2^64; decide
  · rw [blockSize]
    have := p.first
    omega
  · rw [blockSize]
    have := p.second
    omega
  · rw [h.salt]
    exact p.preserved (by decide) (by decide) p.first p.saltAt
  · rw [h.ikm]
    exact p.preserved (by decide) (by decide) p.second p.ikmAt
  · rw [h.scratch]; exact p.capacity

theorem call : ExtractCall base s (block salt) (block ikm) 48 48 128 := by
  have g := p.area.stack
  have h := p.args
  refine ⟨p.pc,p.live,?_,?_,p.firstWord.1,(p.slot 8 (by decide)).1,p.firstWord.2,
    (p.slot 8 (by decide)).2,p.code,?_,?_,?_,?_,p.hmac⟩
  · rw [p.sp];exact g.mod16 (by decide)
  · rw [p.sp,g.index (by decide)]
    omega
  · rw [p.frame,h.key]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [p.frame,h.msg]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [p.frame,h.buf]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [p.frame,h.mac,p.area.position]
    exact g.disjoint (k:=912) (l:=32) (by decide) (by decide) (by decide)

end Prepared

#print axioms Prepared.call

end Quic.InitialDerive.ARM64.Extract

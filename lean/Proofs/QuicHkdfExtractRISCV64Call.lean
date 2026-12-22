import Proofs.QuicHkdfExtractRISCV64Prepare

namespace Quic.HkdfExtract.RISCV64
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : CPU}
variable {salt ikm : Argument}

namespace Prepared

variable (p : Prepared base low dst s salt ikm)
include p

theorem hmac : EntryCall base (extractCallee base s) (block salt) (block ikm) 56 56 160 := by
  have h := p.args
  have grants := resources p.area h p.childAccess
  refine ⟨grants, rfl, ?_, layout p.first, layout p.second, ?_, ?_, Nat.le_refl _, Nat.le_refl _,
    ?_, ?_, ?_, ?_, ?_, by decide, by decide, p.entryCode.preserved p.enter, p.keyCode.preserved p.enter,
    p.finishCode.preserved p.enter, p.hashCode.preserved_by_execution p.enter⟩
  · rw [extractCallee_link,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := p.code.aligned
    omega
  · change 56 < 2^64; decide
  · change 56 < 2^64; decide
  · rw [count p.first];decide
  · rw [count p.second];decide
  · rw [h.salt]
    exact p.preserved (by decide) (by decide) p.first p.saltAt
  · rw [h.ikm]
    exact p.preserved (by decide) (by decide) p.second p.ikmAt
  · rw [h.scratch]; exact p.capacity

theorem call : ExtractCall base s (block salt) (block ikm) 56 56 160 := by
  have g := p.area.stack
  have h := p.args
  refine ⟨p.pc,?_,?_,p.link,p.firstWord.1,p.firstWord.2,p.code,?_,?_,?_,?_,p.hmac⟩
  · rw [p.sp];exact g.mod16 (by decide)
  · rw [p.sp,g.index (by decide)]
    omega
  · rw [p.frame,h.key]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [p.frame,h.msg]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [p.frame,h.buf]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [p.frame,h.mac]
    exact fun a hit => p.area.separate a (g.sub (by decide) (by decide) a hit.1) hit.2

end Prepared

#print axioms Prepared.call

end Quic.HkdfExtract.RISCV64

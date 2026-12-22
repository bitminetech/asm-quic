import Proofs.QuicHkdfExtractARM64Area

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

theorem resources (a : Area base low dst) (args : HmacArgs low dst s)
    (access : AccessOK low dst s.mem) : EntryResources base s 56 56 160 := by
  constructor
  all_goals try simp only [args.workspace,args.key,args.msg,args.buf,args.mac,args.sp,
    args.salt,args.ikm,args.scratch,args.output]
  · rw [a.stack.index (by decide)]
    omega
  · exact a.stack.mod16 (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.aligned
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.outputEnd
  · exact a.shaEnd
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=0) (j:=800) (k:=1200) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=0) (j:=800) (k:=1200) (by decide) (by decide) _ h.1)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=928) (j:=160) (k:=1200) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=928) (j:=160) (k:=1200) (by decide) (by decide) _ h.1)
  · exact fun p h => a.separate p (a.stack.sub (i:=816) (j:=56) (k:=1200) (by decide) (by decide) _ h.2) h.1
  · exact fun p h => a.separate p (a.stack.sub (i:=872) (j:=56) (k:=1200) (by decide) (by decide) _ h.2) h.1
  · exact fun p h => (a.shaFree p h.2).2 h.1
  · exact fun p h => access.read p (a.stack.sub (i:=816) (j:=56) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=872) (j:=56) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=928) (j:=160) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=928) (j:=160) (k:=1088) (by decide) (by decide) _ h)
  · exact access.output
  · exact fun p h => access.read p (a.stack.sub (i:=0) (j:=800) (k:=1088) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=0) (j:=800) (k:=1088) (by decide) (by decide) _ h)

end Quic.HkdfExtract.ARM64

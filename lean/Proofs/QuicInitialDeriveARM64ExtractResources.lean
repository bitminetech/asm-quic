import Proofs.QuicInitialDeriveARM64ExtractArea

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

theorem resources (a : Area base low dst) (args : HmacArgs low dst s)
    (access : AccessOK low dst s.mem) : EntryResources base s 48 48 128 := by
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
  · rw [a.position]
    exact a.stack.disjoint (i:=0) (j:=800) (k:=912) (l:=32) (by decide) (by decide) (by decide)
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=0) (j:=800) (k:=1216) (by decide) (by decide) _ h.1)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · rw [a.position]
    exact a.stack.disjoint (i:=976) (j:=128) (k:=912) (l:=32) (by decide) (by decide) (by decide)
  · exact fun p h => (a.shaFree p h.2).1 (a.stack.sub (i:=976) (j:=128) (k:=1216) (by decide) (by decide) _ h.1)
  · rw [a.position]
    exact a.stack.disjoint (i:=912) (j:=32) (k:=816) (l:=48) (by decide) (by decide) (by decide)
  · rw [a.position]
    exact a.stack.disjoint (i:=912) (j:=32) (k:=864) (l:=48) (by decide) (by decide) (by decide)
  · exact fun p h => (a.shaFree p h.2).2 h.1
  · exact fun p h => access.read p (a.stack.sub (i:=816) (j:=48) (k:=1104) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=864) (j:=48) (k:=1104) (by decide) (by decide) _ h)
  · exact fun p h => access.read p (a.stack.sub (i:=976) (j:=128) (k:=1104) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=976) (j:=128) (k:=1104) (by decide) (by decide) _ h)
  · exact access.output
  · exact fun p h => access.read p (a.stack.sub (i:=0) (j:=800) (k:=1104) (by decide) (by decide) _ h)
  · exact fun p h => access.write p (a.stack.sub (i:=0) (j:=800) (k:=1104) (by decide) (by decide) _ h)

end Quic.InitialDerive.ARM64.Extract

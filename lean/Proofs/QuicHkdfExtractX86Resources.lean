import Proofs.QuicHkdfExtractX86Area

namespace Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : Val} {s : Cpu}

theorem resources (a : Area base low dst) (args : HmacArgs low dst s)
    (link : s.mem.readSize .q (s.regs.get .rsp) = routineAddress base extract + 9#64) :
    EntryResources base s 56 56 160 (grants base low dst).authority := by
  constructor
  all_goals try simp only [args.workspace,args.key,args.msg,args.buf,args.ret,args.mac,args.sp,
    args.salt,args.ikm,args.scratch,args.output, link]
  · rw [a.stack.index (by decide)]
    omega
  · exact a.stack.mod16 (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.mod8 (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.stack.valid (by decide) (by decide)
  · exact a.outputEnd
  · exact a.stack.valid (by decide) (by decide)
  · exact a.shaEnd
  · exact a.codeEnd key (by simp [localBodies])
  · exact a.codeEnd entry (by simp [localBodies])
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=0) (j:=824) (k:=1232) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.readOnly p (.inl h.2)).1 (a.stack.sub (i:=0) (j:=824) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inr ⟨key,by simp [localBodies],h.2⟩)).1 (a.stack.sub (i:=0) (j:=824) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inr ⟨entry,by simp [localBodies],h.2⟩)).1 (a.stack.sub (i:=0) (j:=824) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => a.separate p (a.stack.sub (i:=824) (j:=8) (k:=1232) (by decide) (by decide) _ h.1) h.2
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact a.stack.disjoint (by decide) (by decide) (by decide)
  · exact fun p h => a.separate p (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h.1) h.2
  · exact fun p h => (a.readOnly p (.inr ⟨entry,by simp [localBodies],h.2⟩)).1 (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inl h.2)).1 (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h.1)
  · exact fun p h => (a.readOnly p (.inl h.2)).2 h.1
  · exact fun p h => a.stackValid p (a.stack.sub (i:=880) (j:=56) (k:=1232) (by decide) (by decide) _ h)
  · exact fun p h => a.stackValid p (a.stack.sub (i:=936) (j:=56) (k:=1232) (by decide) (by decide) _ h)
  · exact fun p h => a.stackValid p (a.stack.sub (i:=992) (j:=160) (k:=1232) (by decide) (by decide) _ h)
  · exact a.outputValid
  · exact fun p h => a.stackValid p (a.stack.sub (i:=0) (j:=824) (k:=1232) (by decide) (by decide) _ h)
  · exact fun p h => a.textValid p (.inl h)
  · exact fun p h => a.textValid p (.inr ⟨key,by simp [localBodies],h⟩)
  · exact fun p h => a.textValid p (.inr ⟨entry,by simp [localBodies],h⟩)
  · rw [← args.sp,link]
    exact (a.code extract (by simp [localBodies]) 9 (by decide)).1
  · simpa using (a.code finish (by simp [localBodies]) 0 (by decide)).1
  · exact ⟨(a.code finish (by simp [localBodies]) 33 (by decide)).1,
      (a.code finish (by simp [localBodies]) 175 (by decide)).1⟩
  · exact fun p h => Or.inl (a.stack.sub (i:=880) (j:=56) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inl (a.stack.sub (i:=936) (j:=56) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inl (a.stack.sub (i:=992) (j:=160) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inr (Or.inr h)
  · exact fun p h => Or.inl (a.stack.sub (i:=0) (j:=824) (k:=1152) (by decide) (by decide) _ h)
  · exact fun p h => Or.inl (a.stack.sub (i:=0) (j:=824) (k:=840) (by decide) (by decide) _ h)
  · exact fun p h => Or.inr h
  · intro i hi
    exact Or.inl (caller_region_contains_offset (imageRegion (shaAddress base)) a.shaEnd i
      (Nat.lt_of_lt_of_le hi (by decide +kernel : codeEnd ≤ image.size)))

end Quic.HkdfExtract.X86_64

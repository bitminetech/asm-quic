import Proofs.QuicInitialDeriveX86ExtractPrepare

namespace Quic.InitialDerive.X86_64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : Val} {s : Cpu}
open Crypto.HKDFSHA256.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell)
variable {salt ikm : List UInt8}

namespace Prepared

variable (p : Prepared base low dst s salt ikm)
include p

theorem hmac : EntryCall base (extractCallee base s) (block salt) (block ikm) 48 48 128
    (grants base low dst).authority := by
  have h := p.args
  have code := p.childCode
  refine ⟨layout p.first, layout p.second, Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, ?_, ?_, ?_, resources p.area h p.linkWord, code.bodies entry (by simp [localBodies]),
    code.bodies Crypto.HMACSHA256.X86_64.key (by simp [localBodies]),code.sha,fetchAuthority p.area h code⟩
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
  · rfl
  · exact enterStack_live s p.live
  · exact (enterStack_df s p.live).trans p.forward

theorem call : ExtractCall base s (block salt) (block ikm) 48 48 128
    (grants base low dst).authority := by
  have g := p.area.stack
  have frame : extractFrame s = slice low 824 16 := by rw [extractFrame,p.push]; rfl
  have slot : extractReturnSlot s = slice low 840 8 := by rw [extractReturnSlot,p.sp]; rfl
  have h := p.args
  refine ⟨p.pc,p.live,p.forward,p.code.bodies extract (by simp [localBodies]),?_,?_,?_,p.link,
    ?_,?_,?_,?_,?_,?_,?_,?_,p.hmac⟩
  · intro i hi
    have c := p.area.body extract (by simp [localBodies]) i hi
    exact ⟨p.area.textValid _ c,c,p.area.blocked _ c⟩
  · rintro _ ⟨i,hi,rfl⟩
    change i < 8 at hi
    change canonical (s.regs.get .rsp - 16#64 + BitVec.ofNat 64 i) = true ∧
      (grants base low dst).write (s.regs.get .rsp - 16#64 + BitVec.ofNat 64 i)
    rw [p.push]
    have m := caller_region_contains_offset (slice low 824 8) (g.valid (by decide) (by decide)) i hi
    exact ⟨p.area.stackValid _ (g.sub (by decide) (by decide) _ m),.inl (g.sub (by decide) (by decide) _ m)⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (show ReadWord (grants base low dst).authority (s.regs.get .rsp) by
      rw [p.sp]; exact p.area.slot _ (by decide)) i hi
  · rw [p.sp,g.index (by decide)]
    omega
  · rw [slot];exact g.valid (by decide) (by decide)
  · rw [frame,h.key]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [frame,h.msg]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [frame,h.buf]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [frame,h.mac,p.area.position]
    exact g.disjoint (k:=976) (l:=32) (by decide) (by decide) (by decide)
  · rw [slot,h.buf]; exact g.disjoint (by decide) (by decide) (by decide)
  · rw [slot,h.mac,p.area.position]
    exact g.disjoint (k:=976) (l:=32) (by decide) (by decide) (by decide)

end Prepared

#print axioms Prepared.call

end Quic.InitialDerive.X86_64.Extract

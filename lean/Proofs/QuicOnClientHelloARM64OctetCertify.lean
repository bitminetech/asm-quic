import Expected.QuicOnClientHelloARM64OctetWordImage
import Proofs.QuicOnClientHelloSlots
import Proofs.QuicOnClientHelloBytePrep
import Proofs.QuicOnClientHelloARM64OctetExecute

namespace Quic.OnClientHello.ARM64.Octet
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.Rd8 (relativeAddress)

private theorem byteSlotAddress (b : Buffers) (i : Nat) :
    Rd8.relativeAddress (slot os.profile b 0) i = slot os.profile b i :=
  slot_address _ _ _

theorem decoderEdge (e : Loaded l a) (k : ByteField) :
    (a.calls (decoderSite os k)).actualCall = a.b.entry + BitVec.ofNat 64 (callOffset k) ∧
    (Region.mk (a.calls (decoderSite os k)).actualCall 8).Valid := by
  have eq := resumeAddress e k
  have off : (a.calls (decoderSite os k)).actualCall + 4 = a.b.entry + BitVec.ofNat 64 (callOffset k + 4) := by
    cases os <;> exact eq
  have addr : (a.calls (decoderSite os k)).actualCall = a.b.entry + BitVec.ofNat 64 (callOffset k) := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at off
    exact (show ∀ x y z : Address, x + z = y + z → x = y from by intros;bv_omega) _ _ _ off
  refine ⟨addr,?_⟩
  rw [addr]
  exact subvalid e.geometry.code (inside_offset e.geometry.code (d := callOffset k) (w := 8)
    (by rw [size os];cases k <;> decide) (by decide))

theorem certifyByte (e : Loaded l a) (z : DecoderImage a) (k : ByteField)
    (f : Framed a s) (pc : s.pc = a.b.child .rd8)
    (live : s.status = .Running)
    (sp : s.sp = a.b.fp os.profile)
    (arg : Quic.Rd8.ARM64.input s = slot os.profile a.b 0)
    (cap : Quic.Rd8.ARM64.availablePtr s = slot os.profile a.b 8)
    (out : Quic.Rd8.ARM64.output s = slot os.profile a.b 16)
    (len : Quic.Rd8.ARM64.available s = 1)
    (ret : reg s 30 = resume k a.b) :
    RegisteredEntry os (a.calls (decoderSite os k)) s := by
  have g := e.geometry
  obtain ⟨wire,count,result,io,co⟩ := g.byteDecoder
  have code := g.decoderCode z.code z.apart
  have link := ret.trans (resumeAddress e k).symm
  obtain ⟨addr,extent⟩ := decoderEdge e k
  have image : ImageFrame a s :=
    ⟨Quic.StreamAdvance.ARM64.MemoryFrame.outside f,Quic.StreamAdvance.ARM64.MemoryFrame.perm f⟩
  have atReturn : (resume k a.b).toNat % 4 = 0 ∧ s.mem.canExec (resume k a.b) 4 = true := by
    have fits : (callOffset k+4)/4 < words.length := by cases k <;> decide
    have h := (Framed.text e f).wrapper ⟨_,fits⟩
    cases k <;> exact ⟨h.1,h.2.1⟩
  have core : Quic.Rd8.ARM64.Entry (a.b.child .rd8) s := by
    have aligned : (reg s 30).toNat % 4 = 0 := by rw [ret];exact atReturn.1
    refine ⟨z.image s image,pc,live,by rw [sp,g.fp_aligned],aligned,z.code,
      by rw [arg,len];exact wire,by rw [cap];exact count,by rw [out];exact result,
      by rw [out];exact code,by rw [arg,out,len];exact io,by rw [out,cap];exact co,?_,?_,?_⟩
    · rw [cap]
      exact Framed.read e f _ _ (.inr (.inr (.inl (subinside (Geometry.scratchStack _ _)
        (g.slotInside (i := 8) (by omega) (by decide))))))
    · intro _ i hi
      rw [arg,byteSlotAddress]
      exact Framed.read e f _ _ (.inr (.inr (.inl (subinside (Geometry.scratchStack _ _)
        (g.slotInside (i := i) (by omega) (by decide))))))
    · rw [out]
      exact Framed.write e f _ _ (g.slotWord (i := 16) (by omega))
  rw [childBase e k] at core
  have exec := atReturn.2
  rw [← resumeAddress e k] at exec
  cases os <;> exact ⟨core,link,extent,exec⟩

end Quic.OnClientHello.ARM64.Octet

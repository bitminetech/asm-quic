import Expected.QuicOnClientHelloX86OctetWordImage
import Proofs.QuicOnClientHelloSlots
import Proofs.QuicOnClientHelloBytePrep
import Proofs.QuicOnClientHelloX86OctetExecute

namespace Quic.OnClientHello.X86_64.Octet
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.Rd8 (relativeAddress)

theorem decoderEdge (e : Loaded l a) (k : ByteField) :
    (a.calls (decoderSite os k)).actualCall = a.b.entry + BitVec.ofNat 64 (callOffset k) ∧
    (Region.mk (a.calls (decoderSite os k)).actualCall 6).Valid := by
  have eq := resumeAddress e k
  have off : (a.calls (decoderSite os k)).actualCall + 5 = a.b.entry + BitVec.ofNat 64 (callOffset k + 5) := by
    cases os <;> exact eq
  have addr : (a.calls (decoderSite os k)).actualCall = a.b.entry + BitVec.ofNat 64 (callOffset k) := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at off
    exact (show ∀ x y z : Address, x + z = y + z → x = y from by intros;bv_omega) _ _ _ off
  refine ⟨addr,?_⟩
  rw [addr]
  exact subvalid e.geometry.code (inside_offset e.geometry.code (d := callOffset k) (w := 6)
    (by rw [size os];cases k <;> decide) (by decide))

theorem certifyByte (e : Loaded l a) (z : DecoderImage a) (k : ByteField)
    (f : Framed a s) (pc : s.rip = a.b.child .rd8)
    (live : s.ms = none)
    (df : s.flags.df = false) (sp : s.regs.rsp = a.b.fp os.profile - 8)
    (arg : Quic.Rd8.X86_64.input s = slot os.profile a.b 0)
    (cap : Quic.Rd8.X86_64.availablePtr s = slot os.profile a.b 8)
    (out : Quic.Rd8.X86_64.output s = slot os.profile a.b 16)
    (len : Quic.Rd8.X86_64.available s = 1)
    (ret : s.mem.readSize .q s.regs.rsp = resume k a.b) :
    RegisteredEntry os (a.calls (decoderSite os k)) s := by
  have g := e.geometry
  obtain ⟨wire,count,result,io,co⟩ := g.byteDecoder
  have code := g.decoderCode z.code z.apart
  have link := ret.trans (resumeAddress e k).symm
  obtain ⟨addr,extent⟩ := decoderEdge e k
  have arch : os.profile.stack = 8 := by cases os <;> rfl
  obtain ⟨slotOk,_,aligned⟩ := g.retSlot arch
  obtain ⟨stack,ro,nine⟩ := g.decoderReturn arch
  have ram {v : Address} {n : Nat} (fits : inside (a.b.scratch os.profile) v n) :
      ∀ i < n, canonical (relativeAddress v i) = true :=
    fun i hi => (e.writable _ (.inr (.inl (offset_in g.scratch fits hi)))).2
  have dest : canonical (resume k a.b) = true :=
    (e.executable _ (g.site (d := callOffset k+5) (by rw [size os];cases k <;> decide))).2
  have core : Quic.Rd8.X86_64.Entry (a.b.child .rd8) s := by
    refine ⟨z.image s f,pc,live,by rw [sp];exact aligned,z.code,
      by rw [arg,len];exact wire,by rw [cap];exact count,by rw [out];exact result,
      by rw [sp];exact stack,by rw [out];exact code,by rw [arg,out,len];exact io,
      by rw [out,cap];exact co,by rw [sp,out];exact ro,z.canonicalCode,?_,?_,?_,?_,by rw [ret];exact dest,df⟩
    · rw [arg,len]
      exact ram (g.slotInside (i := 0) (n := 1) (by omega) (by decide))
    · rw [cap]
      exact ram (g.slotInside (i := 8) (by omega) (by decide))
    · rw [out]
      exact ram (g.slotInside (i := 16) (by omega) (by decide))
    · rw [sp]
      exact ram slotOk
  rw [childBase e k] at core
  rw [← sp] at nine
  cases os <;> exact ⟨core,link,extent,nine⟩

end Quic.OnClientHello.X86_64.Octet

import Proofs.QuicBytesIsX86_64Call
import Proofs.QuicPeerIDOkX86Args
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

theorem Args.sizes (h : Args base s t) :
    Quic.BytesIs.X86_64.count t = BitVec.ofNat 64 (idCount s) ∧
    Quic.BytesIs.X86_64.extent t = BitVec.ofNat 64 (Quic.PeerIDOk.X86_64.extent s) := by
  rw [Quic.BytesIs.X86_64.count,Quic.BytesIs.X86_64.extent,h.count,h.extent]
  exact ⟨h.values.first,h.values.second⟩

theorem Args.checked (h : Args base s t) (e : Entry win base s) :
    Quic.BytesIs.X86_64.DirectEntry (comparePC base) (equalPC base) (base+362) t := by
  have f := h.values.stable
  have lo := e.stackLower
  have away (i : Nat) (hi : i < 8) : ¬free s (Quic.Equal.address t.regs.r8 i) := by
    rw [h.out,Quic.Equal.address,locAdd]
    unfold free stackFree outside
    rw [locNat e (by omega)];omega
  refine ⟨⟨h.pc,h.live,?_,(e.compareSeparate 27 (by decide)).2,?_,
    ?_,?_,?_⟩,rfl,h.ret,?_,(e.equalSeparate 9 (by decide)).2,(e.equalSeparate 38 (by decide)).2,?_⟩
  · intro i hi
    have fit : i < 33 := hi
    exact (f.away e (e.compareSeparate _ fit).1).trans (e.compareLoaded _ hi)
  · simpa [offset] using (e.equalSeparate 0 (by decide)).2
  · rw [h.ret];exact e.codeValid 362 (by decide)
  · intro i hi j hj eq
    exact away i hi (eq.symm ▸ (e.compareSeparate _ hj).1)
  · intro i hi j hj eq
    rw [h.out,h.sp,Quic.Equal.address,Quic.Equal.address,locAdd] at eq
    have dst := locNat e (i:=272 + i) (by omega)
    have src := slotNat e (n:=44) (by decide)
    have eq' := congrArg BitVec.toNat eq
    rw [dst,offset_nat _ _ (by omega)] at eq'
    omega
  · intro i hi
    have fit : i < 68 := hi
    exact (f.away e (e.equalSeparate _ fit).1).trans (e.equalLoaded _ hi)
  · intro i hi j hj eq
    exact away i hi (eq.symm ▸ (e.equalSeparate _ hj).1)

end Quic.PeerIDOk.X86_64

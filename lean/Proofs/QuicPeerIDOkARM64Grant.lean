import Proofs.QuicBytesIsARM64Call
import Proofs.QuicPeerIDOkARM64Args
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

theorem Stable.compare (h : Stable s m) (e : Entry base delta s) :
    Quic.BytesIs.ARM64.HasImage (comparePC base) Quic.BytesIs.ARM64.jumpWord m := by
  intro i
  have fit : i.val < 12 := i.isLt
  obtain ⟨al,exec,read⟩ := e.compareLoaded i
  let a := Quic.BytesIs.ARM64.site (comparePC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (comparePC base) (4*i.val+j) from plus _ _ _]
    exact h.clearRead e (e.compareFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  change m.allPerm _ a 4 = true
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

theorem Stable.equal (h : Stable s m) (e : Entry base delta s) :
    Quic.Equal.ARM64.HasImage (equalPC base) m := by
  intro i
  have fit : i.val < 17 := i.isLt
  obtain ⟨al,exec,read⟩ := e.equalLoaded i
  let a := Quic.Equal.ARM64.site (equalPC base) i.val
  have same (j : Nat) (hj : j < 4) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
    rw [show a + BitVec.ofNat 64 j = offset (equalPC base) (4*i.val+j) from plus _ _ _]
    exact h.clearRead e (e.equalFree _ (by omega))
  refine ⟨al,?_,(read32_agrees _ _ _ same).trans read⟩
  change m.allPerm _ a 4 = true
  rw [allPerm_agrees s.mem m _ _ _ same]
  exact exec

theorem Args.sizes (h : Args base s t) :
    Quic.BytesIs.ARM64.count t = BitVec.ofNat 64 (idCount s) ∧
    Quic.BytesIs.ARM64.extent t = BitVec.ofNat 64 (Quic.PeerIDOk.ARM64.extent s) := by
  rw [Quic.BytesIs.ARM64.count,Quic.BytesIs.ARM64.extent,h.count,h.extent]
  exact ⟨h.values.first,h.values.second⟩

theorem Args.checked (h : Args base s t) (e : Entry base delta s) :
    Quic.BytesIs.ARM64.DirectEntry (comparePC base) (equalPC base) (base+360) t := by
  have f := h.values.stable
  have away (i : Nat) (hi : i < 8) : ¬free s (Quic.Equal.address (t.readReg64 .x4) i) := by
    rw [h.out,Quic.Equal.address,locAdd]
    exact fun hit => locBusy e (i:=336) (k:=8) (by unfold Writable;decide) hi (.inl hit)
  refine ⟨⟨h.pc,h.live,f.compare e,Quic.BytesIs.ARM64.measuredJump,?_,?_,?_,?_⟩,?_,h.ret,
    f.equal e,?_,?_,?_⟩
  · rw [h.count];exact f.read e (by decide)
  · rw [h.extent];exact f.read e (by decide)
  · rw [h.out];exact f.grant e (by decide)
  · intro i hi j hj eq
    apply away i hi
    rw [Quic.Equal.address,eq];exact e.compareFree j hj
  · unfold Quic.BytesIs.ARM64.tailPC Quic.BytesIs.ARM64.site equalPC
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · intro i hi
    have := idBound s
    rw [h.sizes.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hi
    rw [h.left,idPtr,Quic.Equal.address,locAdd]
    exact f.read e (by omega)
  · intro i hi
    have := e.idBound
    rw [h.sizes.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hi
    rw [h.right,Quic.Equal.address,show expected s + BitVec.ofNat 64 i = offset (tls s) (656 + i) from plus _ 656 i]
    exact f.keep.readable _ _ (e.tlsRead _ _ (by omega))
  · intro i hi j hj eq
    exact away i hi (eq.symm ▸ e.equalFree j hj)

end Quic.PeerIDOk.ARM64

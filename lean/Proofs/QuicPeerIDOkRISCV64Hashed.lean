import Proofs.QuicPeerIDOkRISCV64Middle


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

theorem tagKept (e : Entry p base s perm) (g : Entered p base s t)
    (frame : Frame t u (inner p s)) : rd p u (slot s 33) = tag := by
  refine Eq.trans ?_ g.word
  apply mapped_agrees
  intro i hi
  rw [slot,addOffset]
  exact view_agrees frame _ (e.outerSep _ (by omega) (by omega))

theorem tagBytes (h : rd p t (slot s 33) = tag) :
    (view p t).byteAt (cursor s 270) = 18 ∧ (view p t).byteAt (cursor s 271) = 32 := by
  unfold rd at h
  have a := mapped_octet (view p t) (slot s 33) 6 (by decide)
  have b := mapped_octet (view p t) (slot s 33) 7 (by decide)
  rw [h,slot,addOffset] at a b
  exact ⟨a.symm,b.symm⟩

theorem resumed {body} (e : Entry p base s perm) (g : Entered p base s t)
    (h : HashRun p base s t body u) :
    Fixed p base s u 238 ∧ rd p u (slot s 33) = tag ∧
    collect (view p u).byteAt (digestPtr s) 32 =
      (EthLib.Cryptography.Hash.Sha256.hash32 (collect (view p s).byteAt (host s) (size p s)).toByteArray).toList := by
  obtain ⟨_,_,pc,sp,saved,init,frame,out⟩ := h
  refine ⟨⟨⟨pc,g.frame.1.trans frame.1,?_⟩,sp,?_,?_,init,?_⟩,tagKept e g frame,?_⟩
  · intro i hi
    exact (frame.2 _ (fun hit => hi (.inr hit))).trans (g.frame.2 _ hi)
  · exact (hasSaved (i:=3) (by decide)).mpr ((saved 3 (by decide) (by decide)).trans
      ((hasSaved (i:=3) (by decide)).mp g.bp))
  · exact (hasSaved (i:=4) (by decide)).mpr ((saved 4 (by decide) (by decide)).trans
      ((hasSaved (i:=4) (by decide)).mp g.len))
  · intro i hi
    refine Eq.trans ?_ (g.slots _ hi)
    apply mapped_agrees
    intro j hj
    rw [slot,addOffset]
    exact view_agrees frame _ (e.outerSep _ (by omega) (by omega))
  · rw [out,show buf s + 24 = cursor s 136 from addOffset _ 112 24,g.bytes]

theorem longID {body} (e : Entry p base s perm) (g : Entered p base s t)
    (h : HashRun p base s t body u) (long : ¬ size p s ≤ 42) :
    ∃ v, Path base u [quiet base 238] v ∧ Ready p base s v := by
  obtain ⟨f,tagged,hash⟩ := resumed e g h
  obtain ⟨a,b⟩ := f.pos.addi e (zero _) (.inl rfl) 20 (valid 20 (by decide)) 34 site238
  refine ⟨_,a,f.temp b (by decide) (by decide) (by decide),?_,?_⟩
  · rw [idSize,if_neg long]
    exact written b (by decide)
  · obtain ⟨first,second⟩ := tagBytes tagged
    change collect (view p u).byteAt _ _ = _
    have length : (collect (view p s).byteAt (host s) (size p s)).length = size p s := by simp [collect]
    rw [idSize,if_neg long,show 34 = 32+2 from rfl,prefixed,peerID,length,if_neg long,
      first,show cursor s 270 + 1 = cursor s 271 from addOffset _ 270 1,
      show cursor s 270 + 2 = digestPtr s from addOffset _ 270 2,second,hash]
    rfl

end Quic.PeerIDOk.RISCV64

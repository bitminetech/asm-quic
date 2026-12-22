import Expected.QuicMessageHashRISCV64Outcome
import Proofs.QuicMessageHashRISCV64Invoke

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem toOutput {pre body post} (h : Native.Run p base s pre body post) :
    ∃ out, RunTo p base s out pre body post := by
  obtain ⟨c,t,out,r⟩ := h
  exact ⟨out,c,t,r⟩

def original (p : Placement) (s : RAMMachine) :=
  payload (view p s).byteAt (tls s) (count p s)

theorem Entered.digestEq (h : Entered p base s t) (e : Entry p base s perm) :
    (digest p t (tlsPointer t+704)).toList = hashed (original p s) := by
  have bytes : dataBytes p t (tls s + 704 + 24) (count p s) =
      collect (view p s).byteAt (tls s + 728) (count p s) := by
    unfold dataBytes collect
    apply List.map_congr_left
    intro i hi
    have fit := List.mem_range.mp hi
    have bound : count p s ≤ 7440 := e.layout.2.2.2.2.2.2.2.1
    apply congrArg UInt8.ofBitVec
    rw [BitVec.add_assoc (tls s) 704 24]
    change (view p t).byteAt (offset (tls s) 728 + BitVec.ofNat 64 i) =
      (view p s).byteAt (offset (tls s) 728 + BitVec.ofNat 64 i)
    rw [addOffset]
    exact unchanged h.frame p _ (e.tlsSep _ (by omega))
  change (EthLib.Cryptography.Hash.Sha256.hash32
    (dataBytes p t (tlsPointer t+704+24) (Native.countAt p t)).toByteArray).toList = _
  rw [h.countEq e,h.tlsEq,bytes]
  rfl

theorem Slots.child (h : Slots p s t 13) (e : Entry p base s perm) (f : Frame t u (inner p s)) :
    Slots p s u 13 := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  apply mapped_agrees
  intro j hj
  rw [slot,addOffset]
  exact unchanged f p _ (e.outerSep _ (by omega))

structure StateAt (p : Placement) (base : Address) (s t : RAMMachine) (off n : Nat) : Prop where
  pos : At p base s t off
  sp : HasWord t 2 (stack s)
  bp : HasWord t 18 (tls s)
  slots : Slots p s t 13
  progress : Progress (tls s) (original p s) (view p t).byteAt (view p t).byteAt n

theorem resumed (e : Entry p base s perm) (h : Entered p base s t) {pre body post}
    (run : RunTo p (hashPC base) t u pre body post) :
    StateAt p base s u 34 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,_,regs,out,frame⟩ := run
  rw [h.innerEq] at frame
  rw [h.digestEq e,h.tlsEq] at out
  rw [h.linkEq] at pc
  refine ⟨⟨pc,frame_trans (frame_weaken h.frame (fun _ q => .inl q))
    (frame_weaken frame (fun _ q => .inr (.inl q)))⟩,sp.trans h.sp,
    (regs 3 (by decide)).trans h.bp,h.slots.child e frame,beginCopy ?_⟩
  exact matches_collect (n:=32) out

end Quic.MessageHash.RISCV64

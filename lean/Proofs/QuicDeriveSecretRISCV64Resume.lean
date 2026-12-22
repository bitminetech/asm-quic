import Expected.QuicDeriveSecretRISCV64Outcome
import Proofs.QuicDeriveSecretRISCV64Invoke
import Proofs.QuicDeriveSecretRISCV64Bridge

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.MessageHash.RISCV64 (RunTo)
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

structure Resumed (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 42
  sp : HasWord t 2 (stack s)
  bp : HasWord t 18 (tls s)
  secret : HasWord t 19 (pointers s).secret
  label : HasWord t 20 (pointers s).label
  length : HasWord t 21 (pointers s).length
  dst : HasWord t 22 (pointers s).dst
  slots : Slots p s t 13
  effect : Hashed (bottom s) 1632 (pointers s) (count p s) (view p s).byteAt (view p t).byteAt

theorem resumed (e : Entry p base s perm) (h : Entered p base s t) {pre body post}
    (run : RunTo p (hashPC base) t u pre body post) :
    Resumed p base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,_,regs,out,frame⟩ := run
  rw [h.innerEq] at frame
  rw [h.digestEq e,h.tlsEq] at out
  rw [h.linkEq] at pc
  refine ⟨⟨pc,frame_trans (frame_weaken h.frame (fun _ q => .inl q))
    (frame_weaken frame (fun _ q => .inr (.inl q)))⟩,sp.trans h.sp,
    (regs 3 (by decide)).trans h.bp,(regs 4 (by decide)).trans h.secret,
    (regs 5 (by decide)).trans h.label,(regs 6 (by decide)).trans h.length,
    (regs 7 (by decide)).trans h.dst,h.slots.child e frame,?_,?_⟩
  · exact matches_collect (n:=32) out
  · intro a far d
    obtain ⟨l,r⟩ := e.stackAlias a far d
    exact (unchanged frame p _ r).trans (unchanged h.frame p _ l)

end Quic.DeriveSecret.RISCV64

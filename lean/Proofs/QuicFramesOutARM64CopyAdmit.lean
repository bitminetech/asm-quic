import Proofs.QuicFramesOutCopyFacts
import Proofs.QuicFramesOutARM64CopyUnique
import Proofs.QuicCopyARM64Baseline
import Proofs.QuicFramesOutARM64ThroughHeader
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


def payload {os : OS} (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) :=
  copyKey os.profile a.b a.calls (a.b.atByte n) (sourceAt a.b q) (sendCount a.b q)

def copyEvents {os : OS} (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) :=
  Quic.Copy.ARM64.traceAt (payload a q n)

structure AtCopy {os : OS} (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) (s : Arm64.State) : Prop where
  frame : Framed a s
  room : PayloadRoom a.b q n
  aligned : copyAligned a.b q n
  amount : wordAt (bytes s.mem) (cell os.profile a.b (countSlot os.profile)) = sendWord a.b q
  pc : s.pc = a.b.child .copy
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  destination : reg s 0 = a.b.atByte n
  source : reg s 1 = sourceAt a.b q
  size : reg s 2 = cell os.profile a.b (countSlot os.profile)
  link : reg s 30 = continuation (a.calls (copySite os.profile))

theorem AtCopy.small (k : AtCopy a q n s) : sendCount a.b q < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) k.room.range) (cryptoSmall a.b)

open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)
open Quic.Copy.Registered (EntryGeometry)

theorem AtCopy.image (k : AtCopy a q n s) (z : CopyImage a) :
    Quic.Copy.ARM64.HasImage (a.b.child .copy) s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.frame)
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtCopy.geometry (k : AtCopy a q n s) (e : Loaded l a) (z : CopyImage a) :
    EntryGeometry os.profile (payload a q n) :=
  k.room.grant e.geometry a.calls k.aligned z.valid (fun v hv hit => (z.protectedData v hit).2.2.1 hv)

theorem copy_slice {r : Region} {v : Address} {count i n : Nat} (valid : (Region.mk v count).Valid)
    (span : inside r v count) (fit : i+n ≤ count) (nonzero : n ≠ 0) :
    inside r (Quic.Copy.address v i) n :=
  subinside span (inside_offset valid fit (Nat.pos_of_ne_zero nonzero))

theorem AtCopy.granted (k : AtCopy a q n s) (e : Loaded l a) (z : CopyImage a) :
    Quic.Copy.ARM64.Loaded (copyOS os) (copyLoad os (a.calls (copySite os.profile))) s ∧
      Quic.Copy.ARM64.key (os := copyOS os) (copyLoad os (a.calls (copySite os.profile))) s = payload a q n := by
  have src : Quic.Copy.ARM64.getSrc s = (payload a q n).src := k.source
  have dst : Quic.Copy.ARM64.getDst s = (payload a q n).dst := k.destination
  have arg : Quic.Copy.ARM64.getCount s = cell os.profile a.b (countSlot os.profile) := k.size
  have count : (s.mem.read64 (Quic.Copy.ARM64.getCount s)).toNat = sendCount a.b q := by
    rw [arg,read_word _ _ (subvalid e.geometry.stack (countArea e.geometry)),k.amount,sendWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt k.small]
  have sp := k.sp
  have entry : (copyLoad os (a.calls (copySite os.profile))).actualEntry = (a.b.child .copy) := by
    cases os <;> exact copyTarget e.located
  have ret : Copy.Registered.continuation (copyLoad os (a.calls (copySite os.profile))) = (payload a q n).returnPC := by
    cases os <;> exact rfl
  have key : Quic.Copy.ARM64.key (os := copyOS os) (copyLoad os (a.calls (copySite os.profile))) s = payload a q n := by
    rw [Quic.Copy.ARM64.key,count,src,dst,arg,sp,entry,ret]; rfl
  refine ⟨⟨?_,k.pc.trans entry.symm,k.live,?_,?_,?_,?_,?_⟩,key⟩
  · rw [key]; cases os <;> exact k.geometry e z
  · rw [entry]; exact k.image z
  · rw [arg]; exact k.frame.read e _ _ (.inr (.inr (.inr (countArea e.geometry))))
  · rw [count,src,dst]
    intro i width fit
    by_cases empty : width = 0
    · subst width; exact ⟨rfl,rfl⟩
    have g := k.geometry e z
    have len : (payload a q n).count = sendCount a.b q := rfl
    rw [← len] at fit
    exact ⟨k.frame.read e _ _ (.inl (copy_slice g.srcValid (k.room.src e.geometry) fit empty)),
      k.frame.write e _ _ (.inr (.inr (.inl (copy_slice g.dstValid (k.room.dst e.geometry) fit empty))))⟩
  · rw [k.sp];exact e.geometry.nested_aligned.trans (by cases os <;> rfl)
  · rw [ret];exact k.link

end Quic.FramesOut.ARM64

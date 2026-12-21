import Proofs.QuicPacketBuildZeroFacts
import Proofs.QuicPacketBuildARM64ZeroUnique
import Proofs.QuicZeroARM64Baseline
import Proofs.QuicPacketBuildARM64ZeroSetup

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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



def clearKey {os : OS} (a : Invocation os) :=
  zeroKey os.profile a.b a.calls

def zeroEvents {os : OS} (a : Invocation os) :=
  Quic.Zero.ARM64.traceAt (clearKey a)

structure AtZero {os : OS} (a : Invocation os) (s : Arm64.State) : Prop where
  frame : Framed a s
  amount : wordAt (bytes s.mem) (cell os.profile a.b (countSlot os.profile)) = 160
  pc : s.pc = a.b.child .clear
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  destination : reg s 0 = a.b.packet
  size : reg s 1 = cell os.profile a.b (countSlot os.profile)
  link : reg s 30 = continuation (a.calls (zeroSite os.profile))

open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)
open Quic.Zero.Registered (EntryGeometry)

theorem AtZero.image (k : AtZero a s) (z : ZeroImage a) :
    Quic.Zero.ARM64.HasImage (a.b.child .clear) s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.frame)
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtZero.geometry (k : AtZero a s) (e : Loaded l a) (z : ZeroImage a) :
    EntryGeometry os.profile (clearKey a) :=
  zeroGeometry e.geometry a.calls z.valid (fun v hv hit => (z.protectedData v hit).2.1 hv)

theorem zero_slice {r : Region} {v : Address} {count i n : Nat} (valid : (Region.mk v count).Valid)
    (span : inside r v count) (fit : i+n ≤ count) (nonzero : n ≠ 0) :
    inside r (Quic.Zero.address v i) n :=
  subinside span (inside_offset valid fit (Nat.pos_of_ne_zero nonzero))

theorem AtZero.granted (k : AtZero a s) (e : Loaded l a) (z : ZeroImage a) :
    Quic.Zero.ARM64.Loaded (zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) s ∧
      Quic.Zero.ARM64.key (os := zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) s = clearKey a := by
  have dst : Quic.Zero.ARM64.getDst s = (clearKey a).dst := k.destination
  have arg : Quic.Zero.ARM64.getCount s = cell os.profile a.b (countSlot os.profile) := k.size
  have count : (s.mem.read64 (Quic.Zero.ARM64.getCount s)).toNat = 160 := by
    rw [arg,read_word _ _ (subvalid e.geometry.stack (countArea e.geometry)),k.amount];rfl
  have sp := k.sp
  have entry : (zeroLoad os (a.calls (zeroSite os.profile))).actualEntry = (a.b.child .clear) := by
    cases os <;> exact zeroTarget e.located
  have ret : Zero.Registered.continuation (zeroLoad os (a.calls (zeroSite os.profile))) = (clearKey a).returnPC := by
    cases os <;> exact rfl
  have key : Quic.Zero.ARM64.key (os := zeroOS os) (zeroLoad os (a.calls (zeroSite os.profile))) s = clearKey a := by
    rw [Quic.Zero.ARM64.key,count,dst,arg,sp,entry,ret]; rfl
  refine ⟨⟨?_,k.pc.trans entry.symm,k.live,?_,?_,?_,?_,?_⟩,key⟩
  · rw [key]; cases os <;> exact k.geometry e z
  · rw [entry]; exact k.image z
  · rw [arg]; exact k.frame.read e _ _ (.inr (.inr (.inr (countArea e.geometry))))
  · rw [count,dst]
    intro i width fit
    by_cases empty : width = 0
    · subst width; exact rfl
    exact k.frame.write e _ _ (.inr (.inl (inside_offset e.geometry.record (d := i)
      fit (Nat.pos_of_ne_zero empty))))
  · rw [k.sp];exact e.geometry.nested_aligned.trans (by cases os <;> rfl)
  · rw [ret];exact k.link

end Quic.PacketBuild.ARM64

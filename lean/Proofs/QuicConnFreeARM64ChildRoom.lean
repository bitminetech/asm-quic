import Proofs.QuicConnFreeARM64Stream
import Proofs.QuicConnFreeARM64Link
import Proofs.QuicConnFreeChild
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem child_return (e : Loaded load a) :
    (streamArgs (buffers a)).ret = StreamFree.Registered.continuation a.calls.stream := by
  have eq := e.link.childPC e.incoming.1
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [← entry] at eq
  rw [StreamFree.Registered.continuation,eq]
  cases os <;> simp only [streamArgs,BitVec.add_assoc] <;> rfl

theorem child_back (e : Loaded load a) :
    ((buffers a).code os.profile).Contains (streamArgs (buffers a)).ret :=
  e.geometry.site .wrapper (d := 268) (by rw [(sizes os (buffers a)).wrapper]; decide)

theorem child_stack (e : Loaded load a) :
    (streamArgs (buffers a)).sp.toNat % 16 = 0 ∧
    StreamFree.Registered.Geometry os.profile (streamArgs (buffers a)) := by
  let p := buffers a
  have sz := sizes os p
  have aligned : p.sp.toNat % 16 = 0 := e.stackAligned
  have limit : stackWritable os.profile ≤ p.sp.toNat := e.geometry.stackNonWrapping
  rw [sz.stack] at limit
  have base : p.stackBase os.profile = p.sp - 256 := by unfold Buffers.stackBase; rw [sz.stack]; rfl
  have cell : outputCell p = p.stackBase os.profile + BitVec.ofNat 64 232 := by
    rw [base]
    unfold outputCell frameBase
    bv_omega
  have length : StreamFree.Registered.stackWritable os.profile = 128 := by cases os <;> rfl
  have eq : (streamArgs p).stackBase os.profile = p.stackBase os.profile := by
    unfold StreamFree.Registered.Buffers.stackBase Buffers.stackBase
    rw [length, sz.stack]
    change p.sp - 128 - 128 = p.sp - 256
    bv_omega
  have sp : (streamArgs p).sp.toNat = p.sp.toNat - 128 := by
    change (p.sp - 128).toNat = _
    rw [BitVec.toNat_sub,show (128 : Address).toNat = 128 by rfl]
    omega
  have addr : (streamArgs p).offset.toNat = (p.stackBase os.profile).toNat + 232 := by
    change (outputCell p).toNat = _
    rw [cell]
    exact Quic.HeapAlloc.Registered.offset_nat (r := p.stackRead os.profile) e.geometry.stackValid
      (w := 8) (by change 232 + 8 ≤ stackWritable os.profile + _; rw [sz.stack]; omega) (by decide)
  change (streamArgs p).sp.toNat % 16 = _ ∧ StreamFree.Registered.Geometry _ (streamArgs p)
  rw [sp]
  refine ⟨by omega,(includes p os e.geometry).childGeometry e.geometry rfl ?_ ?_ ?_ (child_back e)⟩
  · rw [addr,base,BitVec.toNat_sub,show (256 : Address).toNat = 256 by rfl]
    omega
  · rw [length,sp]; omega
  · change ((streamArgs p).stackBase os.profile).toNat +
      (StreamFree.Registered.stackWritable os.profile + _) ≤ _
    rw [eq,length,sz.caller,addr]
    omega

end Quic.ConnFree.ARM64

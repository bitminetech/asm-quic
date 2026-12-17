import Proofs.QuicConnFreeRISCV64Stream
import Proofs.QuicConnFreeRISCV64Link
import Proofs.QuicConnFreeChild
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem child_return (e : Loaded load a) :
    (streamArgs (buffers a)).ret = StreamFree.Registered.continuation a.calls.stream := by
  have eq := e.link.childPC e.incoming.1
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [← entry] at eq
  rw [StreamFree.Registered.continuation,eq]
  simp only [streamArgs,BitVec.add_assoc] <;> rfl

theorem child_back (e : Loaded load a) :
    ((buffers a).code .linuxRV).Contains (streamArgs (buffers a)).ret :=
  e.geometry.site .wrapper (d := 214) (by rw [(sizes (buffers a)).wrapper]; decide)

theorem child_stack (e : Loaded load a) :
    (streamArgs (buffers a)).sp.toNat % 16 = 0 ∧
    StreamFree.Registered.Geometry .linuxRV (streamArgs (buffers a)) := by
  let p := buffers a
  have sz := sizes p
  have aligned : p.sp.toNat % 16 = 0 := e.stackAligned
  have limit : stackWritable .linuxRV ≤ p.sp.toNat := e.geometry.stackNonWrapping
  rw [sz.stack] at limit
  have base : p.stackBase .linuxRV = p.sp - 288 := by unfold Buffers.stackBase; rw [sz.stack]; rfl
  have cell : outputCell p = p.stackBase .linuxRV + BitVec.ofNat 64 264 := by
    rw [base]
    unfold outputCell frameBase
    bv_omega
  have length : StreamFree.Registered.stackWritable .linuxRV = 144 := by rfl
  have eq : (streamArgs p).stackBase .linuxRV = p.stackBase .linuxRV := by
    unfold StreamFree.Registered.Buffers.stackBase Buffers.stackBase
    rw [length, sz.stack]
    change p.sp - 144 - 144 = p.sp - 288
    bv_omega
  have sp : (streamArgs p).sp.toNat = p.sp.toNat - 144 := by
    change (p.sp - 144).toNat = _
    rw [BitVec.toNat_sub,show (144 : Address).toNat = 144 by rfl]
    omega
  have addr : (streamArgs p).offset.toNat = (p.stackBase .linuxRV).toNat + 264 := by
    change (outputCell p).toNat = _
    rw [cell]
    exact Quic.HeapAlloc.Registered.offset_nat (r := p.stackRead .linuxRV) e.geometry.stackValid
      (w := 8) (by change 264 + 8 ≤ stackWritable .linuxRV + _; rw [sz.stack]; omega) (by decide)
  change (streamArgs p).sp.toNat % 16 = _ ∧ StreamFree.Registered.Geometry _ (streamArgs p)
  rw [sp]
  refine ⟨by omega,(includes p e.geometry).childGeometry e.geometry rfl ?_ ?_ ?_ (child_back e)⟩
  · rw [addr,base,BitVec.toNat_sub,show (288 : Address).toNat = 288 by rfl]
    omega
  · rw [length,sp]; omega
  · change ((streamArgs p).stackBase .linuxRV).toNat +
      (StreamFree.Registered.stackWritable .linuxRV + _) ≤ _
    rw [eq,length,sz.caller,addr]
    omega

end Quic.ConnFree.RISCV64

import Proofs.QuicRefAckedRISCV64Grants
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}

theorem StreamStart.loaded (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) {off : Nat}
    (im : StreamImages a s (streamArgs a d s) off eng) :
    StreamAcked.RISCV64.Loaded (d.load .stream) (streamInvoke a d s i) := by
  let p := buffers a
  have g := e.geometry
  have b := bound_calls e d
  have eq : StreamAcked.RISCV64.buffers (streamInvoke a d s i) = streamBuffers d p := h.args e d
  have geo := g.stream b env.code (initial_align e)
  have al := g.child_align (initial_align e)
  refine ⟨rfl,?_,?_,h.registers e,?_,?_,?_,?_,?_,im.body,im.protectedText,
    fun t fr => e.live t (h.more fr),fun t fr => e.translation t (h.more fr),
    fun t fr => im.fetch t (h.more fr),
    fun v q n w => e.writeInjective v q n (h.write e w),
    fun v n w => e.writeLinear v n (h.write e w),
    fun v n w => e.writesApart v n (h.write e w),
    fun t fr v n r => e.loads t (h.more fr) v n (h.read e r),
    fun t fr v n w => e.stores t (h.more fr) v n (h.write e w)⟩
  · rw [destination b];exact h.pc
  · change s.regs.get? .x1 = some (continuation (d.load .stream))
    rw [continuation_eq b];exact h.link
  · rw [eq];exact h.linked e
  · rw [eq];exact geo
  · rw [eq];exact al
  · rw [b.dest,buffer_entry e]
    change (l.actualEntry + 4848#64).toNat % 4 = 0
    have := e.codeAligned
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · change Sail.BitVec.access (continuation (d.load .stream)) 0 = 0#1
    rw [b.ret,buffer_entry e]
    exact address_aligned e _ (by decide)

end Quic.RefAcked.RISCV64

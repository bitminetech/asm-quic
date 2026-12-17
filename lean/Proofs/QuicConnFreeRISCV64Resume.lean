import Proofs.QuicConnFreeRISCV64Dispatch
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

variable {out : Bytes} {j : Nat}

theorem spill_separate (e : Loaded load a) (i : Nat) (hi : i < (saved a).length)
    (k : Nat) (hk : k < 8) :
    StreamFree.Registered.untouched .linuxRV (streamArgs (buffers a))
      (saveBase (buffers a) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) := by
  have loc := Quic.HeapAlloc.Registered.offset_in e.geometry.stackValid (spill_scope e i hi) hk
  refine ⟨fun hit => e.geometry.stateApart _ List.mem_cons_self _ hit loc,?_⟩
  have sz := sizes (buffers a)
  let p := buffers a
  have base : saveBase p = p.stackBase .linuxRV + BitVec.ofNat 64 144 := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  have length : StreamFree.Registered.stackWritable .linuxRV = 144 := by rfl
  have eq : (streamArgs p).stackBase .linuxRV = p.stackBase .linuxRV := by
    unfold StreamFree.Registered.Buffers.stackBase Buffers.stackBase
    rw [length, sz.stack]
    change p.sp - 144 - 144 = p.sp - 288
    bv_omega
  intro hit
  have lt : (saveBase p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat <
      ((streamArgs p).stackBase .linuxRV).toNat + StreamFree.Registered.stackWritable .linuxRV := hit.2
  change i < 13 at hi
  rw [length,eq,base,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at lt
  have addr : (p.stackBase .linuxRV + BitVec.ofNat 64 (144 + (8 * i+k))).toNat =
      (p.stackBase .linuxRV).toNat + (144 + (8 * i+k)) :=
    Quic.HeapAlloc.Registered.offset_nat (r := p.stackRead .linuxRV) e.geometry.stackValid (w := 1)
      (by change _ ≤ stackWritable .linuxRV + _; rw [sz.stack]; omega) (by decide)
  rw [addr] at lt
  omega

theorem ChildStart.resume (e : Loaded load a) (h : ChildStart a m s)
    {input : StreamFree.Registered.Resources (bytes a s) (childBuffers a s)}
    (done : Quic.StreamFree.RISCV64.Done (invoked a s input) out t)
    (next : HasWord s 18 (BitVec.ofNat 64 j)) (regs : LoopRegs a s) :
    Control a out t ∧ t.regs.get? .PC = some (address (buffers a).entry 214) ∧
    HasWord t 18 (BitVec.ofNat 64 j) ∧ LoopRegs a t := by
  have eq : Quic.StreamFree.RISCV64.buffers (invoked a s input) = streamArgs (buffers a) := h.args e
  have inc := includes (buffers a) e.geometry
  have pc := done.pc
  have view := done.view
  rw [eq] at pc view
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    apply h.spill.keep
    intro i hi
    apply congrArg (BitVec.ofNat 64)
    apply StreamDropRx.readLE_agree
    intro k hk
    have away := spill_separate e i hi k hk
    rw [← eq] at away
    have kept := done.frame.2 _ away
    have bound : (saveBase (buffers a) + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2^64 :=
      subvalid e.geometry.stackValid (spill_scope e i hi)
    have addr : ∀ v : Address, v.toNat + 8 ≤ 2^64 →
        (v + BitVec.ofNat 64 k).toNat = v.toNat + k := by
      intro v hv; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    rw [addr _ bound] at kept
    exact kept
  obtain ⟨_,keep,ram,retains⟩ := done.abi
  have f := h.frame.1
  have frame : Framed a t := by
    refine ⟨⟨fun r hr => (f.regs r hr).trans (keep r (fun bad => hr (.inl bad))),
      fun i hi => (f.ram i hi).trans (ram i hi),fun i hi => retains _ (f.retains i hi)⟩,?_⟩
    intro v free
    apply Eq.trans _ (h.frame.2 v free)
    apply done.frame.2
    rw [eq]
    exact ⟨free.1,fun inside => free.2 (submem inc.stackWrite inside)⟩
  refine ⟨⟨frame,view,spill,?_,?_,?_⟩,pc,?_,?_,?_⟩
  · exact (keep .x2 (by simp [StreamFree.RISCV64.volatileReg,ScratchRegister])).symm.trans h.stack
  · exact (keep .x25 (by simp [StreamFree.RISCV64.volatileReg,ScratchRegister])).symm.trans h.state
  · exact (keep .x9 (by simp [StreamFree.RISCV64.volatileReg,ScratchRegister])).symm.trans h.conn
  · exact (keep .x18 (by simp [StreamFree.RISCV64.volatileReg,ScratchRegister])).symm.trans next
  · exact (keep .x19 (by simp [StreamFree.RISCV64.volatileReg,ScratchRegister])).symm.trans regs.1
  · exact (keep .x20 (by simp [StreamFree.RISCV64.volatileReg,ScratchRegister])).symm.trans regs.2

end Quic.ConnFree.RISCV64

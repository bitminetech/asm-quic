import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64ChildFrame
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (Guest writable writer Outside Frame changed)
open Quic.Vget (relativeAddress)

theorem writable_scope (e : Loaded l a) {v : Address} (w : writable (recordGuest a d s) v) :
    childWrite .linuxRV (buffers a) v := by
  let g := recordGuest a d s
  rcases w with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · apply record_child e.geometry d
    have sub := (record_stack e.geometry d).2.1
    have valid : ((recordBuffers (buffers a) d).stack .linuxRV).Valid :=
      Nat.le_trans sub.2 e.geometry.stackValid
    exact offset_in valid (show inside ((recordBuffers (buffers a) d).stack .linuxRV) g.fp 128
      from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  · exact .inl (offset_in e.geometry.stateValid
      (show inside (buffers a).ram g.out g.extent from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem canWrite_child {v : Address} (scope : childWrite .linuxRV (buffers a) v) :
    canWrite (buffers a) v 1 := by
  refine ⟨.inl rfl,Nat.mod_one _,?_⟩
  rcases scope with ram|⟨stack,_⟩
  · exact .inl ⟨ram.1,ram.2⟩
  · exact .inr ⟨stack.1,stack.2⟩

theorem child_unique (e : Loaded l a) {v w : Address} (scope : childWrite .linuxRV (buffers a) v)
    (same : a.physical v = a.physical w) : v = w := by
  have h := e.writeInjective v w 1 (canWrite_child scope) 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at h
  exact h same

theorem child_protected (e : Loaded l a) {v : Address} (scope : childWrite .linuxRV (buffers a) v) :
    ¬ a.footprint (a.physical v).toNat := by
  have h := e.writesApart v 1 (canWrite_child scope) 0 (by decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using h

theorem guest_outside (e : Loaded l a) (d : Children l) (s : RAMMachine) {i : Nat}
    (kept : ∀ v, childWrite .linuxRV (buffers a) v → i ≠ (a.physical v).toNat) :
    Outside (recordGuest a d s) (buffers a).extent i :=
  ⟨fun j hj => kept _ (writable_scope (d := d) (s := s) e (.inl ⟨j,hj,rfl⟩)),
   fun j hj => kept _ (writable_scope (d := d) (s := s) e (.inr ⟨j,hj,rfl⟩))⟩

theorem address_outside (e : Loaded l a) (d : Children l) (s : RAMMachine) {v : Address}
    (free : ¬ childWrite .linuxRV (buffers a) v) :
    Outside (recordGuest a d s) (buffers a).extent (a.physical v).toNat := by
  apply guest_outside e d s
  intro w scope eq
  exact free ((child_unique e scope (BitVec.eq_of_toNat_eq eq.symm)) ▸ scope)

theorem child_frame (e : Loaded l a) (h : CallFrame a s) {m : RAMMachine}
    (f : Frame (recordGuest a d s) m) : CallFrame a m := by
  refine ⟨fun r hr => (h.1 r hr).trans (f.regs r ?_).symm,?_,h.retains.trans f.retains⟩
  · intro used
    apply hr
    simp only [changed,DropSpaceRecords.RISCV64.ScratchRegister,List.mem_cons,List.not_mem_nil,
      or_false] at used
    unfold volatileReg
    rcases used with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · intro i phi
    have out := guest_outside e d s (i := i) fun v scope eq =>
      child_protected e scope (eq ▸ phi)
    exact (h.2 i phi).trans (f.ram i out).symm

theorem record_frame (e : Loaded l a) (d : Children l)
    (mem : DropSpaceRecords.RISCV64.MemoryFrame (recordGuest a d s) t (buffers a).extent) :
    MemoryFrame (childWrite .linuxRV (buffers a)) (bytes a s) (bytes a t) := by
  intro v free
  rw [bytes_address,bytes_address]
  unfold mappedRead
  rw [mem _ (address_outside e d s free)]
  rfl

end Quic.DiscardSpace.Machine.RISCV64

import Expected.QuicDiscardSpacePublic
import Proofs.QuicDiscardSpaceRISCV64Complete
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.HeapAlloc (Heap Block readLE)
set_option maxHeartbeats 330000
open Quic.HeapFree (allocatedBlock allocatedBlock_spec coalesce)
open Quic.StreamDropRx (released_mem released releasedList heapAfterRelease)
variable {k : BufferKind} {d : Children l}

theorem after_shape {m m' : Bytes} {n n' off : Nat} {h : Heap m n} {h' : Heap m' n'}
    (same : topology h = topology h') {b b' : Block}
    (pick : allocatedBlock h off = some b) (pick' : allocatedBlock h' off = some b') :
    topology (heapAfterRelease h pick) = topology (heapAfterRelease h' pick') := by
  simp only [topology,Topology.mk.injEq] at same
  obtain ⟨start,top,member,lists⟩ := same
  have blocks (b : Block) : b ∈ h.blocks ↔ b ∈ h'.blocks := Iff.of_eq (congrFun member b)
  obtain ⟨mem,_,ptr⟩ := allocatedBlock_spec pick
  obtain ⟨mem',_,ptr'⟩ := allocatedBlock_spec pick'
  have offEq : b.offset = b'.offset := by
    rw [← start] at ptr'
    unfold HeapFree.payloadOffset at ptr ptr'
    omega
  have eq := HeapFree.RISCV64.header_unique h mem ((blocks b').mpr mem') offEq
  subst b'
  let r := coalesce h (h.top - b.order) b.offset b.order
  let r' := coalesce h' (h'.top - b.order) b.offset b.order
  have runs : r = r' := by
    unfold r r'
    rw [top]
    exact HeapFree.RISCV64.coalesce_topology h h' blocks _ _ _
  simp only [topology,Topology.mk.injEq]
  refine ⟨start,top,?_,?_⟩
  · funext a
    apply propext
    change a ∈ released r b h.blocks ↔ a ∈ released r' b h'.blocks
    rw [runs,released_mem h.uniqueBlock,released_mem h'.uniqueBlock,blocks]
  · change releasedList r h.freeList = releasedList r' h'.freeList
    rw [runs,lists]

theorem transition_unique {z z' y y' : Topology} {off off' : Nat} (x : Transition z off y)
    (x' : Transition z' off' y') (same : z = z') (eq : off = off') : y = y' := by
  cases x with
  | empty =>
    cases x' with
    | empty => exact same
    | free h pick =>
      obtain ⟨_,_,addr⟩ := allocatedBlock_spec pick
      unfold HeapFree.payloadOffset HeapAlloc.headerBytes at addr
      omega
  | free h pick =>
    cases x' with
    | empty =>
      obtain ⟨_,_,addr⟩ := allocatedBlock_spec pick
      unfold HeapFree.payloadOffset HeapAlloc.headerBytes at addr
      omega
    | free h' pick' =>
      cases eq
      exact after_shape same pick pick'

def publicFree (p : Buffers) (d : Children l) (k : BufferKind) (z : Topology) (off : Nat) :
    HeapFree.Registered.Public :=
  ⟨freeBuffers p d k,off,z.start,z.top,z.member,z.lists⟩

theorem FreeStart.key (h : FreeStart a k s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.Registered.publicKey (bytes a s)
      (HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap =
      publicFree (buffers a) d k (topology heap) (freePayload a s) := by
  have src : reg s .x11 = (buffers a).arg .linuxRV := by

    have g : s.regs.get? .x11 = some ((buffers a).arg .linuxRV) := h.source
    unfold reg
    rw [g];rfl
  have off : HeapFree.Registered.offsetWord (bytes a s)
      (HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap)) = freePayload a s := by
    change readLE (bytes a s) (reg s .x11).toNat 8 = _
    rw [src];rfl
  unfold HeapFree.Registered.publicKey publicFree
  rw [off]
  exact congrArg (fun ptr => HeapFree.Registered.Public.mk ptr (freePayload a s)
    heap.start heap.top (· ∈ heap.blocks) heap.freeList) (h.args e d heap)

variable {b : Invocation} {l' : Load .linuxRV} {d' : Children l'}

theorem ReleaseShown.unique {shape shape' : Topology} {off off' : Nat} {es fs : List Event}
    (le : Loaded l a) (re : Loaded l' b) (ptrs : freeBuffers (buffers a) d k = freeBuffers (buffers b) d' k)
    (left : ReleaseShown a d k shape off es) (right : ReleaseShown b d' k shape' off' fs)
    (same : shape = shape') (eq : off = off') : es = fs := by
  obtain ⟨s,h,heap,m,p,valid,leftTrace⟩ := left
  obtain ⟨t,g,heap',m',p',valid',rightTrace⟩ := right
  have inputs (sh sh' : Topology) (i j : Nat) (hs : sh = sh') (hp : i = j) :
      publicFree (buffers a) d k sh i = publicFree (buffers b) d' k sh' j := by
    unfold publicFree
    rw [ptrs,hs,hp]
  have sameKey := (h.key le d heap).trans
    ((inputs _ _ _ _ (m.trans (same.trans m'.symm)) (p.trans (eq.trans p'.symm))).trans
      (g.key re d' heap').symm)
  have traces := HeapFree.RISCV64.traceFor_eq (h.valid heap valid (d.load k.site).actualEntry)
    (g.valid heap' valid' (d'.load k.site).actualEntry) sameKey
  exact leftTrace.trans (traces.trans rightTrace.symm)

end Quic.DiscardSpace.Machine.RISCV64

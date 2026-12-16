import Proofs.QuicConfirmRISCV64Complete
import Proofs.QuicDiscardSpaceRISCV64ReleaseTrace

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (Topology topology Evolution)

def publicFree (p : Buffers) (d : Children l) (z : Topology) (off : Nat) :
    HeapFree.Registered.Public :=
  ⟨freeBuffers p d,off,z.start,z.top,z.member,z.lists⟩

theorem FreeStart.key (h : FreeStart a s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.Registered.publicKey (bytes a s)
      (HeapFree.RISCV64.buffers (d.load Site.tls).actualEntry (h.invocation heap)) (h.invocation heap).heap =
      publicFree (buffers a) d (topology heap) (freePayload a s) := by
  have src : reg s .x11 = (buffers a).freeArg .linuxRV := by

    have g : s.regs.get? .x11 = some ((buffers a).freeArg .linuxRV) := h.source
    unfold reg
    rw [g];rfl
  have off : HeapFree.Registered.offsetWord (bytes a s)
      (HeapFree.RISCV64.buffers (d.load Site.tls).actualEntry (h.invocation heap)) = freePayload a s := by
    change readLE (bytes a s) (reg s .x11).toNat 8 = _
    rw [src];rfl
  unfold HeapFree.Registered.publicKey publicFree
  rw [off]
  exact congrArg (fun ptr => HeapFree.Registered.Public.mk ptr (freePayload a s)
    heap.start heap.top (· ∈ heap.blocks) heap.freeList) (h.args e d heap)

variable {b : Invocation} {l' : Load .linuxRV} {d' : Children l'}

theorem ReleaseShown.unique {shape shape' : Topology} {off off' : Nat} {es fs : List Event}
    (le : Loaded l a) (re : Loaded l' b) (ptrs : freeBuffers (buffers a) d = freeBuffers (buffers b) d')
    (left : ReleaseShown a d shape off es) (right : ReleaseShown b d' shape' off' fs)
    (same : shape = shape') (eq : off = off') : es = fs := by
  obtain ⟨s,h,heap,m,p,valid,leftTrace⟩ := left
  obtain ⟨t,g,heap',m',p',valid',rightTrace⟩ := right
  have inputs (sh sh' : Topology) (i j : Nat) (hs : sh = sh') (hp : i = j) :
      publicFree (buffers a) d sh i = publicFree (buffers b) d' sh' j := by
    unfold publicFree
    rw [ptrs,hs,hp]
  have sameKey := (h.key le d heap).trans
    ((inputs _ _ _ _ (m.trans (same.trans m'.symm)) (p.trans (eq.trans p'.symm))).trans
      (g.key re d' heap').symm)
  have traces := HeapFree.RISCV64.traceFor_eq (h.valid heap valid (d.load Site.tls).actualEntry)
    (g.valid heap' valid' (d'.load Site.tls).actualEntry) sameKey
  exact leftTrace.trans (traces.trans rightTrace.symm)

end Quic.Confirm.Machine.RISCV64

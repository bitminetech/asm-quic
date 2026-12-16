import Proofs.QuicConfirmX86Complete
import Proofs.QuicDiscardSpaceX86ReleaseTrace

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (Topology topology Evolution)

def publicFree (p : Buffers) (d : Children l) (z : Topology) (off : Nat) :
    HeapFree.Registered.Public :=
  ⟨freeBuffers p d,off,z.start,z.top,z.member,z.lists⟩

theorem FreeStart.key (h : FreeStart a s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.Registered.publicKey (bytes s.mem)
      (HeapFree.X86_64.buffers (d.load Site.tls).actualEntry (h.invocation heap)) (h.invocation heap).heap =
      publicFree (buffers a) d (topology heap) (freePayload a s) := by
  have src : s.regs.rsi = (buffers a).freeArg os.profile := by
    exact h.source
  have off : HeapFree.Registered.offsetWord (bytes s.mem)
      (HeapFree.X86_64.buffers (d.load Site.tls).actualEntry (h.invocation heap)) = freePayload a s := by
    change readLE (bytes s.mem) (s.regs.rsi).toNat 8 = _
    rw [src];rfl
  unfold HeapFree.Registered.publicKey publicFree
  rw [off]
  exact congrArg (fun ptr => HeapFree.Registered.Public.mk ptr (freePayload a s)
    heap.start heap.top (· ∈ heap.blocks) heap.freeList) (h.args e d heap)

variable {b : Invocation os} {l' : Load os.profile} {d' : Children l'}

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
  have traces := HeapFree.X86_64.traceFor_eq (h.valid heap valid (d.load Site.tls).actualEntry)
    (g.valid heap' valid' (d'.load Site.tls).actualEntry) sameKey
  exact leftTrace.trans (traces.trans rightTrace.symm)

end Quic.Confirm.Machine.X86_64

import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreeReturn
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

def handle (a : Invocation) (k : BufferKind) (s : RAMMachine) :=
  RangesAdd.readWord (arena a s) (DiscardSpace.space (req a) + k.field)

theorem handle_field (a : Invocation) (k : BufferKind) :
    Field (buffers a) (pn a + BitVec.ofNat 64 k.field) (DiscardSpace.space (req a) + k.field) :=
  pn_field a k.field (by cases k <;> decide) (by cases k <;> decide)

theorem handle_value (a : Invocation) (k : BufferKind) (s : RAMMachine) :
    (handle a k s).toNat = DropSpaceRecords.readWord (arena a s)
      (DiscardSpace.space (req a) + k.field) :=
  StreamAdvance.wordNat _ _

theorem local_value (_e : Loaded l a) (s : RAMMachine) :
    freePayload a s = (getLocal (buffers a) (bytes a s) 0).toNat := by
  unfold freePayload
  rw [local_arg]

  have v : readLE (bytes a s) (localWord (buffers a) 0).toNat 8 < 2^64 := StreamDropRx.readLE_bound (bytes a s) (localWord (buffers a) 0).toNat 8
  unfold getLocal wordAt
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt v]

structure FreePoint (a : Invocation) (k : BufferKind) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset (if k = .send then .records else .tx))
  base : HasWord s 25 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  ptr : HasWord s 19 (pn a)
  timerRegs : TimerRegs s

theorem Retired.point (h : Retired a s) : FreePoint a .send s :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr,h.timerRegs⟩

theorem FreeReturn.point (h : FreeReturn a .send s) : FreePoint a .receive s :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr,h.timerRegs⟩

def freeSetup (p : Buffers) (v : Address) : BufferKind → List Event
  | .send => [event p 76 [(.read,v + 368,8)],
      event p 80 [(.write,localWord p 0,8)],
      event p 82,
      event p 84]
  | .receive => [event p 90 [(.read,v + 392,8)],
      event p 94 [(.write,localWord p 0,8)],
      event p 96,
      event p 98]

theorem launch_link (p : Buffers) (k : Site) (s : RAMMachine) :
    HasWord (launch p k s) 1 (linkPC p k) := by
  let t := launch p k s
  change t.regs.get? .x1 = some (linkPC p k)
  unfold t launch callStep
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),read_put]
  cases k <;> rfl


def HandoffFree (a : Invocation) (k : BufferKind) (s t : RAMMachine) : Prop :=
  Steps (buffers a).entry (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]) s t ∧
  FreeStart a k t ∧ View (buffers a) (arena a t) (arena a s) ∧
  freePayload a t = (handle a k s).toNat

end Quic.DiscardSpace.Machine.RISCV64

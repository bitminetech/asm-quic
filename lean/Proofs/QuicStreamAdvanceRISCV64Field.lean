import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Cmp
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}


abbrev streamPtr (a : Invocation) := streamAddress (buffers a) (streamKey a)

theorem fieldRoom (a : Invocation) {o : Nat} (room : o + 8 ≤ 352) :
    streamKey a + o + 8 ≤ (buffers a).extent := by
  have fit := tableFit a
  unfold streamBytes at fit
  omega

theorem readField (e : Loaded l a) (view : View (buffers a) (arena a s) m)
    (o : Nat) (room : o + 8 ≤ 352) :
    mappedBytes (mapping a s) (streamPtr a + BitVec.ofNat 64 o) 8 =
      readWord m (streamKey a + o) := by
  have bound := fieldRoom a room
  rw [streamPtr,field,← view.word bound]
  change mappedBytes (mapping a s) (ptr (buffers a) (streamKey a + o)) 8 = _
  rw [mappedWord (stateFit e.geometry bound).2.2 (rfl : bytes a s = bytes a s)]
  exact stateWord e.geometry _ bound

theorem canField (e : Loaded l a) {o : Nat} (room : o + 8 ≤ 352) (aligned : o % 8 = 0) :
    canRead (buffers a) (streamPtr a + BitVec.ofNat 64 o) 8 ∧
    canWrite (buffers a) (streamPtr a + BitVec.ofNat 64 o) 8 := by
  rw [streamPtr,field]
  have align : streamKey a % 8 = 0 := a.input.queue.slot.aligned
  exact stateScope e.geometry (fieldRoom a room) (by omega)

theorem locate (e : Loaded l a) (ctl : Control a s) (pc : Located a s i) :
    At (a := a) l s i := by
  refine ⟨?_,ctl.call⟩
  rw [← buffer_entry e];exact pc

theorem locateAt (e : Loaded l a) (pc : At (a := a) l s i) : Located a s i := by
  unfold Located;rw [buffer_entry e];exact pc.pc

theorem Control.same (ctl : Control a s) (f : CallFrame a t)
    (sp : HasWord t 2 (frame (buffers a))) (mem : bytes a t = bytes a s) : Control a t :=
  ⟨f,sp,by rw [mem];exact ctl.memory,by rw [mem];exact ctl.saved⟩

theorem readStream (e : Loaded l a) {dst : Nat} (pc : At (a := a) l s i)
    (site : i ∈ rvSites) (writes : WritesReg dst)
    (base : HasWord s 5 (streamPtr a)) (view : View (buffers a) (arena a s) m)
    (o : Nat) (room : o + 8 ≤ 352) (aligned : o % 8 = 0)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt i)) =
      .LOAD (BitVec.ofNat 12 o, r 5, r (BitVec.ofNat 5 dst), false, 8))
    (off : sign_extend (m := 64) (BitVec.ofNat 12 o) = BitVec.ofNat 64 o) :
    let v := readWord m (streamKey a + o)
    let u := regStep l.actualEntry i s dst v
    Tracked l.actualEntry a.callee.actualEntry [observe (address l.actualEntry i) i s] s u ∧
      At (a := a) l u (i + instructionWidth i) := by
  have step := one_load8 (src := 5) (dst := dst) e pc site (by decide) writes _ base
    _ encoding _ (by rw [off]) (canField e room aligned).1
  rw [readField e view o room] at step
  exact step

end Quic.StreamAdvance.RISCV64

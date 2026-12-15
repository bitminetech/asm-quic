import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Cmp
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}


abbrev streamPtr (a : Invocation os) := streamAddress (buffers a) (streamKey a)

theorem fieldRoom (a : Invocation os) {o : Nat} (room : o + 8 ≤ 352) :
    streamKey a + o + 8 ≤ (buffers a).extent := by
  have fit := tableFit a
  unfold streamBytes at fit
  omega

theorem readField (e : Loaded l a) (view : View (buffers a) (arena a s) m)
    (o : Nat) (room : o + 8 ≤ 352) :
    s.mem.read64 (streamPtr a + BitVec.ofNat 64 o) =
      readWord m (streamKey a + o) := by
  have bound := fieldRoom a room
  rw [streamPtr,field,← view.word bound]
  apply BitVec.eq_of_toNat_eq
  rw [wordNat]
  exact read_arena s.mem e.geometry.stateValid bound

theorem fieldRead (e : Loaded l a) (ctl : Control a s) (o : Nat) (room : o+8 ≤ 352) :
    s.mem.canRead (streamPtr a + BitVec.ofNat 64 o) 8 = true :=
  ctl.read e _ _ (Or.inl (fieldFit e.geometry (tableFit a) o 8 room (by decide)))

theorem fieldWrite (e : Loaded l a) (ctl : Control a s) (o : Nat) (room : o+8 ≤ 352) :
    s.mem.canWrite (streamPtr a + BitVec.ofNat 64 o) 8 = true := by
  rw [ctl.memory.writeable]
  exact e.writable _ _ (Or.inl (fieldFit e.geometry (tableFit a) o 8 room (by decide)))

theorem nextPC {v : Address} {i : Nat} (pc : v = pcAt p i) :
    v + 4 = pcAt p (i+4) := by rw [pc,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem Control.put (ctl : Control a s) (i : BitVec 5) (low : i.toNat < 18) (v : Address) :
    Control a (s.writeReg64 (.gpr i) v).advancePC := by
  have ok : i ≠ 31#5 := by intro eq;subst i;contradiction
  refine ctl.keep rfl rfl rfl ?_ ?_ rfl
  · have neq : 29#5 ≠ i := by intro same;subst i;contradiction
    simp [reg,Quic.HeapFree.ARM64.reg,State.advancePC,State.setPC,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,neq,ok]
  · intro j hi _ _
    have neq : j ≠ i := by intro same;subst j;omega
    simp [State.advancePC,State.setPC,State.writeReg64,RegFile.read,RegFile.write,neq,ok]

end Quic.StreamAdvance.ARM64

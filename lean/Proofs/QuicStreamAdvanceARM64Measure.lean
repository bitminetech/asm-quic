import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Size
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

theorem measure (e : Loaded l a) (ctl : Control a s) (pc : Located a s 96)
    (view : View (buffers a) (arena a s) m) {off : Nat} (room : off+16 ≤ (buffers a).extent)
    (base : reg s 9 = streamPtr a)
    (head : reg s 10 = BitVec.ofNat 64 off) :
    ∃ t, Segment a d (sizeTrace (buffers a) (streamKey a) off) s t ∧
      Located a t 120 ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      reg t 9 = streamPtr a ∧
      reg t 10 = BitVec.ofNat 64 off ∧
      reg t 0 = (buffers a).state ∧
      reg t 11 = chunkPtr (buffers a) off ∧
      reg t 12 = BitVec.ofNat 64 (boundary (streamKey a) m off) ∧
      reg t 13 = frontier (streamKey a) m := by
  let p := buffers a
  let k := streamKey a
  have safe := sizeTraceSafe e.geometry room (tableFit a)
  let u24 := scalar s 24
  have c24 : Control a u24 := ctl.put 0 (by decide) (s.mem.read64 (s.sp + 16))
  have p24 : u24.pc = pcAt p 100 := nextPC (show s.pc = pcAt p 96 from pc)
  let u25 := scalar u24 25
  have c25 : Control a u25 := c24.put 11 (by decide) (reg u24 0 + reg u24 10)
  have p25 : u25.pc = pcAt p 104 := nextPC p24
  let u26 := scalar u25 26
  have c26 : Control a u26 := c25.put 12 (by decide) (s.mem.read64 (reg u25 11 + 8))
  have p26 : u26.pc = pcAt p 108 := nextPC p25
  let u27 := scalar u26 27
  have c27 : Control a u27 := c26.put 13 (by decide) (s.mem.read64 (reg u26 9 + 88))
  have p27 : u27.pc = pcAt p 112 := nextPC p26
  let u28 := scalar u27 28
  have c28 : Control a u28 := c27.put 12 (by decide) (reg u27 13 + reg u27 12)
  have p28 : u28.pc = pcAt p 116 := nextPC p27
  let u29 := scalar u28 29
  have c29 : Control a u29 := c28.put 13 (by decide) (s.mem.read64 (reg u28 9 + 112))
  have p29 : u29.pc = pcAt p 120 := nextPC p28
  have state : reg u24 0 = p.state := by
    change s.mem.read64 (s.sp+16) = _
    rw [ctl.sp];exact ctl.saved.state
  have ptr : reg u25 11 = chunkPtr p off := by
    change reg u24 0 + reg s 10 = _
    rw [state,head];rfl
  have b26 : reg u26 9 = streamPtr a := base
  have b28 : reg u28 9 = streamPtr a := base
  have len : reg u27 12 = BitVec.ofNat 64 (chunkSize m off) := by
    change s.mem.read64 (reg u25 11 + 8) = _
    rw [ptr];exact readChunk e view room
  have start : reg u27 13 = readWord m (k+88) := by
    change s.mem.read64 (reg u26 9 + 88) = _
    rw [b26];exact readField e view 88 (by decide)
  have sum : reg u29 12 = BitVec.ofNat 64 (boundary k m off) := by
    change reg u27 13 + reg u27 12 = _
    rw [start,len,sumBoundary]
  have ack : reg u29 13 = frontier k m := by
    change s.mem.read64 (reg u28 9 + 112) = _
    rw [b28];exact readField e view 112 (by decide)
  have g24 : Grant s 24 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true
    rw [ctl.sp]
    exact ⟨spAligned_of_mod _ (ctl.sp.symm ▸ frame_mod e.geometry e.stackAligned),read_at_frame ctl e 16 (by decide)⟩
  have g26 : Grant u25 26 := by
    change s.mem.canRead (reg u25 11 + 8) 8 = true
    rw [ptr];exact ctl.read e _ _ (Or.inl (chunkInside e.geometry room))
  have g27 : Grant u26 27 := by
    change s.mem.canRead (reg u26 9 + 88) 8 = true
    rw [b26];exact fieldRead e ctl 88 (by decide)
  have g29 : Grant u28 29 := by
    change s.mem.canRead (reg u28 9 + 112) 8 = true
    rw [b28];exact fieldRead e ctl 112 (by decide)
  have img := ctl.image e
  have path : Steps p.entry p.heapEntry (sizeTrace p k off) s u29 := by
    have exec :=  scalarStep (callee := p.heapEntry) (s := s) ⟨24,by decide⟩ img ctl.live pc g24
      (scalarStep (s := u24) ⟨25,by decide⟩ img ctl.live p24 trivial
      (scalarStep (s := u25) ⟨26,by decide⟩ img ctl.live p25 g26
      (scalarStep (s := u26) ⟨27,by decide⟩ img ctl.live p26 g27
      (scalarStep (s := u27) ⟨28,by decide⟩ img ctl.live p27 trivial
      (scalarStep (s := u28) ⟨29,by decide⟩ img ctl.live p28 g29 (.stop u29))))))
    simpa only [observe,sizeTrace,ctl.sp,ptr,b26,b28] using exec
  exact ⟨u29,Segment.straight path safe,p29,c29,rfl,base,head,state,ptr,sum,ack⟩

end Quic.StreamAdvance.ARM64

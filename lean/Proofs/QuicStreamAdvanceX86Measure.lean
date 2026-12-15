import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Size
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

theorem larger (s : Cpu) (x y : Address) :
    let st := Quic.HeapFree.X86_64.cmp s .q x y
    (!st.flags.cf && !st.flags.zf) = true ↔ y.toNat < x.toNat := by
  dsimp only
  rw [Quic.HeapFree.X86_64.comparison_carry,Quic.HeapFree.X86_64.comparison_zero]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,BitVec.toNat_eq]
  omega

theorem measure (e : Loaded l a) (ctl : Control a s) (pc : Located a s 113)
    (view : View (buffers a) (arena a s) m) {off : Nat} (room : off+16 ≤ (buffers a).extent)
    (small : boundary (streamKey a) m off < 2^64) (base : s.regs.rcx = streamPtr a)
    (head : s.regs.rdx = BitVec.ofNat 64 off) :
    ∃ t, Segment a d (sizeTrace (buffers a) (streamKey a) off) s t ∧
      Located a t (if (frontier (streamKey a) m).toNat < boundary (streamKey a) m off then 170 else 132) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      t.regs.rcx = streamPtr a ∧
      t.regs.rdx = BitVec.ofNat 64 off ∧
      t.regs.rdi = (buffers a).state ∧
      t.regs.rax = BitVec.ofNat 64 (boundary (streamKey a) m off) := by
  let p := buffers a
  let k := streamKey a
  have safe := sizeTraceSafe e.geometry room (tableFit a)
  let u113 := scalar p.entry s 113
  let u117 := scalar p.entry u113 117
  let u122 := scalar p.entry u117 122
  let u126 := scalar p.entry u122 126
  let u130 := scalar p.entry u126 130
  have state : u113.regs.rdi = p.state := by
    change s.mem.readSize .q s.regs.rsp = _
    rw [ctl.sp];exact ctl.saved.state
  have ptr : u113.regs.rdi + u113.regs.rdx = chunkPtr p off := by
    rw [state,show u113.regs.rdx = BitVec.ofNat 64 off from head];rfl
  have b117 : u117.regs.rcx = streamPtr a := base
  have b122 : u122.regs.rcx = streamPtr a := base
  have len : u117.regs.rax = BitVec.ofNat 64 (chunkSize m off) := by
    change s.mem.readSize .q (u113.regs.rdi + u113.regs.rdx + 8) = _
    rw [ptr];exact readChunk e view room
  have start : u117.mem.readSize .q (u117.regs.rcx+88) = readWord m (k+88) := by
    rw [b117];exact readField e view 88 (by decide)
  have sum : u122.regs.rax = BitVec.ofNat 64 (boundary k m off) := by
    change u117.regs.rax + u117.mem.readSize .q (u117.regs.rcx + 88) = _
    rw [start,len,BitVec.add_comm,sumBoundary]
  have ack : u122.mem.readSize .q (u122.regs.rcx+112) = frontier k m := by
    rw [b122];exact readField e view 112 (by decide)
  have cmp : (!u126.flags.cf && !u126.flags.zf) = true ↔
      (frontier k m).toNat < boundary k m off := by
    exact (larger u122 u122.regs.rax (u122.mem.readSize .q (u122.regs.rcx+112))).trans (by
      rw [ack];exact frontierLimit small sum)
  have img := ctl.image e
  have code := canonical_code e
  have path : Steps p.entry p.heapEntry (sizeTrace p k off) s u130 := by
    have exec := simpleStep (t := u130) e ctl pc (by decide) (by decide)
      (scalarStep (s := u113) (receive := fun h => ((by decide : 117 ≠ 92) h).elim) 117 (by decide) img rfl ctl.live code (fun h => ((by decide : 117 ≠ 163) h).elim) (fun h => ((by decide : 117 ≠ 201) h).elim)
      (scalarStep (s := u117) (receive := fun h => ((by decide : 122 ≠ 92) h).elim) 122 (by decide) img rfl ctl.live code (fun h => ((by decide : 122 ≠ 163) h).elim) (fun h => ((by decide : 122 ≠ 201) h).elim)
      (scalarStep (s := u122) (receive := fun h => ((by decide : 126 ≠ 92) h).elim) 126 (by decide) img rfl ctl.live code (fun h => ((by decide : 126 ≠ 163) h).elim) (fun h => ((by decide : 126 ≠ 201) h).elim)
      (scalarStep (s := u126) (receive := fun h => ((by decide : 130 ≠ 92) h).elim) 130 (by decide) img rfl ctl.live code (fun h => ((by decide : 130 ≠ 163) h).elim) (fun h => ((by decide : 130 ≠ 201) h).elim) (.stop u130)))))
    simpa only [observe,sizeTrace,ctl.sp,workingStack,ptr,b117,b122] using exec
  refine ⟨u130,Segment.straight path safe,?_,?_,rfl,base,head,state,sum⟩
  · change addr p.entry (if (!u126.flags.cf && !u126.flags.zf) = true then 170 else 132) =
      addr p.entry (if (frontier k m).toNat < boundary k m off then 170 else 132)
    simp only [cmp]
  · refine ctl.keep rfl rfl ?_ rfl rfl
    intro j h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamAdvance.X86_64

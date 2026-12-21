import Proofs.QuicFramesOutPair
import Proofs.QuicFramesOutARM64PairSites
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)

def pairLog (p : Profile) (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+772,4,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+776,4,[(.read,scratchAt p b 8,1)]⟩,
   ⟨b.entry+780,4,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+784,4,[(.read,scratchAt p b 8+1,1)]⟩,
   ⟨b.entry+788,4,[(.write,b.atByte n+1,1)]⟩,
   ⟨b.entry+792,4,[]⟩]

theorem pairScope (e : Loaded l a) (fit : a.b.start+n+2 ≤ 1184) : Scoped os.profile a.b (pairLog os.profile a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 772)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 8,1)) ((lengthReads g).1))) ?_
  refine Scoped.cons (g.observed (d := 780)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 784)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 8+1,1)) ((lengthReads g).2))) ?_
  refine Scoped.cons (g.observed (d := 788)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n+1,1)) (by rw [atByte_next];exact g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pairRoom (go : emitCrypto a.b q = true) :
    a.b.start + offsetEnd a.b q + 2 + sendCount a.b q ≤ 1184 := by
  have room : 11 < 1184 - (a.b.start + q.app.wire.length) :=
    ((cryptoCondition a.b (bytes a.initial.mem) q).mp go).2.2
  have := VarField.offset.small a.b
  unfold offsetEnd sendCount free
  omega

theorem writePair (e : Loaded l a) (w : AfterLength a s q) (go : emitCrypto a.b q = true) :
    let n := offsetEnd a.b q
    ∃ t, Path engine os.profile a.b (pairLog os.profile a.b n) s t ∧
      Active a t 796 (sizeCursor a.b q) ∧
      reg t 0 = (a.b.atByte (n+2)) ∧
      Placed (bytes s.mem) (bytes t.mem) (a.b.atByte n) (lengthBytes a.b q) := by
  intro n
  have h := w.active
  have g := e.geometry
  have fit : a.b.start+n+2 ≤ 1184 := Nat.le_trans (Nat.le_add_right _ _) (pairRoom go)
  obtain ⟨m,bank,view⟩ := w.state
  have hit : (16,a.b.atByte n) ∈ sizeSlots a q := .head _
  have src : s.sp+8 = scratchAt os.profile a.b 8 := by rw [h.sp];cases os <;> rfl
  have next : s.sp+9 = scratchAt os.profile a.b 8+1 := by rw [← src,BitVec.add_assoc];rfl
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have save : s.sp+16 = cell os.profile a.b 16 := by rw [h.sp];rfl
  have p0 : s.pc = a.b.entry+772 := h.pc
  let u1 := inst772 s
  have r0 := at_inst772 (s := s) e h.frame h.live p0 al (h.frame.read e (s.sp+16) 8 (by rw [save];exact bank.cellRead g hit))
  change Path engine os.profile a.b [⟨a.b.entry+772,4,[(.read,s.sp+16,8)]⟩] s u1 at r0
  rw [save] at r0
  have dest : reg u1 0 = a.b.atByte n := by
    change s.mem.read64 (s.sp+16) = _
    rw [save,read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have p1 : u1.pc = a.b.entry+776 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst776 u1
  have r1 := at_inst776 (s := u1) e h.frame h.live p1 al (h.frame.read e (s.sp+8) 1 (by rw [src];exact (lengthReads g).1))
  change Path engine os.profile a.b [⟨a.b.entry+776,4,[(.read,s.sp+8,1)]⟩] u1 u2 at r1
  rw [src] at r1
  have p2 : u2.pc = a.b.entry+780 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst780 u2
  have r2 := at_inst780 (s := u2) e h.frame h.live p2 (h.frame.write e ((reg u1 0)) 1 (by rw [dest];exact g.atByteWrite (by omega)))
  change Path engine os.profile a.b [⟨a.b.entry+780,4,[(.write,(reg u1 0),1)]⟩] u2 u3 at r2
  rw [dest] at r2
  have hit0 : Writable os.profile a.b (a.b.atByte n) := by
    exact .inr (.inr (.inl (g.atByteHit (by omega))))
  have store0 : u3.mem = s.mem.write8 (a.b.atByte n) (s.mem.read8 (scratchAt os.profile a.b 8)) := by
    change s.mem.write8 ((reg u1 0))
      (((s.mem.read8 (s.sp+8)).setWidth 64).setWidth 8) = _
    rw [dest,src];simp
  have f0 : Framed a u3 := h.frame.extend (by rw [store0];exact byteFrame _ hit0 _)
  have wrote0 : ByteWrite (bytes s.mem) (bytes u3.mem) (a.b.atByte n)
      (bytes s.mem (scratchAt os.profile a.b 8).toNat) := by
    rw [store0,byteAtAddress];exact byteWrite _ _ _
  have p3 : u3.pc = a.b.entry+784 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst784 u3
  have r3 := at_inst784 (s := u3) e f0 h.live p3 al (f0.read e (s.sp+9) 1 (by rw [next];exact (lengthReads g).2))
  change Path engine os.profile a.b [⟨a.b.entry+784,4,[(.read,s.sp+9,1)]⟩] u3 u4 at r3
  rw [next] at r3
  have p4 : u4.pc = a.b.entry+788 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst788 u4
  have r4 := at_inst788 (s := u4) e f0 h.live p4 (f0.write e ((reg u1 0)+1) 1 (by rw [dest,atByte_next];exact g.atByteWrite (by omega)))
  change Path engine os.profile a.b [⟨a.b.entry+788,4,[(.write,(reg u1 0)+1,1)]⟩] u4 u5 at r4
  rw [dest] at r4
  have hit1 : Writable os.profile a.b (a.b.atByte n+1) := by
    rw [atByte_next]
    exact .inr (.inr (.inl (g.atByteHit (by omega))))
  have store1 : u5.mem = u3.mem.write8 (a.b.atByte n+1) (u3.mem.read8 (scratchAt os.profile a.b 8+1)) := by
    change u3.mem.write8 ((reg u1 0)+1)
      (((u3.mem.read8 (s.sp+9)).setWidth 64).setWidth 8) = _
    rw [dest,next];simp
  have f1 : Framed a u5 := f0.extend (by rw [store1];exact byteFrame _ hit1 _)
  have wrote1 : ByteWrite (bytes u3.mem) (bytes u5.mem) (a.b.atByte n+1)
      (bytes u3.mem (scratchAt os.profile a.b 8+1).toNat) := by
    rw [store1,byteAtAddress];exact byteWrite _ _ _
  have p5 : u5.pc = a.b.entry+792 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst792 u5
  have r5 := at_inst792 (s := u5) e f1 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+792,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+796 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨f1,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_,w.pair.transfer g fit wrote0 wrote1⟩
  change (reg u1 0)+2 = _
  rw [dest]
  exact atByte_add a.b n 2

end Quic.FramesOut.ARM64

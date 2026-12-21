import Proofs.QuicFramesOutPair
import Proofs.QuicFramesOutX86PairSites
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)

def pairLog (p : Profile) (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+845,4,[(.read,scratchAt p b 8,1)]⟩,
   ⟨b.entry+849,4,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+853,4,[(.read,scratchAt p b 8+1,1)]⟩,
   ⟨b.entry+857,5,[(.write,b.atByte n+1,1)]⟩,
   ⟨b.entry+862,5,[]⟩]

theorem pairScope (e : Loaded l a) (fit : a.b.start+n+2 ≤ 1184) : Scoped os.profile a.b (pairLog os.profile a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 845)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 8,1)) ((lengthReads g).1))) ?_
  refine Scoped.cons (g.observed (d := 849)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 853)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 8+1,1)) ((lengthReads g).2))) ?_
  refine Scoped.cons (g.observed (d := 857)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n+1,1)) (by rw [atByte_next];exact g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 862)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem loadLow (m : Mem) (x : Address) (prev : Val) :
    (Value.trunc .b (Value.writeView .b prev (m.readSize .b x))).setWidth 8 = m.read x := by
  simp [Value.trunc,Value.writeView,Mem.readSize,Size.mask,BitVec.setWidth_and,Mem.readN]
  all_goals try change _ &&& (BitVec.allOnes 8) &&& (BitVec.allOnes 8) = _
  all_goals try rw [BitVec.and_allOnes,BitVec.and_allOnes]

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
      Active a t 867 (sizeCursor a.b q) ∧
      t.regs.rdi = (a.b.atByte (n+2)) ∧
      Placed (bytes s.mem) (bytes t.mem) (a.b.atByte n) (lengthBytes a.b q) := by
  intro n
  have h := w.active
  have g := e.geometry
  have fit : a.b.start+n+2 ≤ 1184 := Nat.le_trans (Nat.le_add_right _ _) (pairRoom go)
  have src : s.regs.rsp+40 = scratchAt os.profile a.b 8 := by rw [h.sp];cases os <;> rfl
  have next : s.regs.rsp+41 = scratchAt os.profile a.b 8+1 := by rw [← src,BitVec.add_assoc];rfl
  have dest : s.regs.r12 = a.b.atByte n := h.cursor
  have p0 : s.rip = a.b.entry+845 := h.pc
  let u1 := inst845 s
  have r0 := at_inst845 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rsp+40,1)]⟩] s u1 at r0
  rw [p0,src] at r0
  have p1 : u1.rip = a.b.entry+849 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst849 u1
  have r1 := at_inst849 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.r12,1)]⟩] u1 u2 at r1
  rw [p1,dest] at r1
  have hit0 : Writable os.profile a.b (a.b.atByte n) := by
    exact .inr (.inr (.inl (g.atByteHit (by omega))))
  have store0 : u2.mem = s.mem.write (a.b.atByte n) (s.mem.read (scratchAt os.profile a.b 8)) := by
    change s.mem.write (s.regs.r12)
      ((Value.trunc .b (Value.writeView .b s.regs.rcx (s.mem.readSize .b (s.regs.rsp+40)))).setWidth 8) = _
    rw [loadLow,dest,src]
  have f0 : Framed a u2 := h.frame.extend (by rw [store0];exact byteFrame _ hit0 _)
  have wrote0 : ByteWrite (bytes s.mem) (bytes u2.mem) (a.b.atByte n)
      (bytes s.mem (scratchAt os.profile a.b 8).toNat) := by
    rw [store0,byteAtAddress];exact byteWrite _ _ _
  have p2 : u2.rip = a.b.entry+853 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst853 u2
  have r2 := at_inst853 (s := u2) e f0 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,s.regs.rsp+41,1)]⟩] u2 u3 at r2
  rw [p2,next] at r2
  have p3 : u3.rip = a.b.entry+857 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst857 u3
  have r3 := at_inst857 (s := u3) e f0 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.write,s.regs.r12+1,1)]⟩] u3 u4 at r3
  rw [p3,dest] at r3
  have hit1 : Writable os.profile a.b (a.b.atByte n+1) := by
    rw [atByte_next]
    exact .inr (.inr (.inl (g.atByteHit (by omega))))
  have store1 : u4.mem = u2.mem.write (a.b.atByte n+1) (u2.mem.read (scratchAt os.profile a.b 8+1)) := by
    change u2.mem.write (s.regs.r12+1)
      ((Value.trunc .b (Value.writeView .b u2.regs.rcx (u2.mem.readSize .b (s.regs.rsp+41)))).setWidth 8) = _
    rw [loadLow,dest,next]
  have f1 : Framed a u4 := f0.extend (by rw [store1];exact byteFrame _ hit1 _)
  have wrote1 : ByteWrite (bytes u2.mem) (bytes u4.mem) (a.b.atByte n+1)
      (bytes u2.mem (scratchAt os.profile a.b 8+1).toNat) := by
    rw [store1,byteAtAddress];exact byteWrite _ _ _
  have p4 : u4.rip = a.b.entry+862 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst862 u4
  have r4 := at_inst862 (s := u4) e f1 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+867 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨f1,p5,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_,w.pair.transfer g fit wrote0 wrote1⟩
  change s.regs.r12+2 = _
  rw [dest]
  exact atByte_add a.b n 2

end Quic.FramesOut.X86_64

import Proofs.QuicFrameAckX86ByteState

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {xs ys : Slots} {k : ReadKind} {cur last : Address} {wire : Wire} {i : Nat}

theorem loadLow (m : Mem) (x : Address) (prev : Val) :
    (Value.trunc .b (Value.writeView .b prev (m.readSize .b x))).setWidth 8 = m.read x := by
  simp [Value.trunc,Value.writeView,Mem.readSize,Size.mask,BitVec.setWidth_and,Mem.readN]
  all_goals try change _ &&& (BitVec.allOnes 8) &&& (BitVec.allOnes 8) = _
  all_goals try rw [BitVec.and_allOnes,BitVec.and_allOnes]

theorem byteRound {k : ReadKind} {origin : Cpu} (e : Loaded l a)
    (c : Children Cpu) (seg : Segment a.b m cur last wire)
    (hi : i < (window k wire).length) (h : ByteAt a k m xs ys origin s cur wire i) :
    ∃ t, Route engine os.profile a.b c ((byteLog k os.profile a.b cur i).map Observation.step) s t ∧
      ByteAt a k m xs ys origin t cur wire (i+1) := by
  let u := byte0 s
  let v := byte1 u
  let w := byte2 v
  let x := byte3 w
  have g := e.geometry
  have here := seg.transfer g h.filled.bank
  have src : s.regs.rdi + s.regs.r9 = relativeAddress cur i := by rw [h.src,h.index];rfl
  have dst : u.regs.rsp + u.regs.r9 + 32 = relativeAddress (a.b.slot os.profile) i := by
    change s.regs.rsp + s.regs.r9 + 32 = _
    rw [h.sp,h.index,Buffers.slot,relativeAddress,BitVec.add_assoc,BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 i)]
    cases os <;> rfl
  have p0 := h.pc
  rw [bytePC,if_pos hi] at p0
  have r0 := bytePath0 k e h.frame h.live p0
  have p1 : u.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 4) := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have r1 := bytePath1 k (s := u) e (h.frame.sameMem rfl) h.live p1
  have data : (Value.trunc .b u.regs.rax).setWidth 8 = (window k wire)[i].toBitVec := by
    refine (loadLow s.mem (s.regs.rdi+s.regs.r9) s.regs.rax).trans ?_
    rw [src,← (here.address hi).2,show bytes s.mem (relativeAddress cur i).toNat = UInt8.ofBitVec (s.mem.read (relativeAddress cur i)) from Quic.StreamAdvance.X86_64.bytes_address _ _]
  have store : v.mem = s.mem.write (relativeAddress (a.b.slot os.profile) i) (window k wire)[i].toBitVec := by
    rw [← data,← dst];rfl
  obtain ⟨f,done⟩ := fillByte (t := v) g h.frame h.filled hi store
  have p2 : v.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 9) := by
    change u.rip + 5 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := bytePath2 k e f h.live p2
  have p3 : w.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 12) := by
    change v.rip + 3 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := bytePath3 k (s := w) e (f.sameMem rfl) h.live p3
  have p4 : x.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 15) := by
    change w.rip + 3 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r4 := bytePath4 k (s := x) e (f.sameMem rfl) h.live p4
  have route : Path engine os.profile a.b (byteLog k os.profile a.b cur i) s (byte4 x) := by
    have steps := r0.append (r1.append (r2.append (r3.append r4)))
    simp [observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,
      p0,p1,p2,p3,p4] at steps
    unfold byteLog
    rw [← src,← dst]
    exact steps
  have inc : x.regs.r9 = BitVec.ofNat 64 (i+1) := by
    change s.regs.r9 + 1 = _
    rw [h.index,(nextIndex hi).1]
  have taken : Cc.b.eval x.flags = decide (i+1 < (window k wire).length) := by
    change (Flags.sub .q (s.regs.r9+1) s.regs.r8 w.flags).cf = _
    rw [h.index,h.len]
    simp only [Flags.sub,Flags.fromResult,Flags.subCF,Value.uval,Value.trunc_q]
    exact decide_eq_decide.mpr (nextIndex hi).2
  have same : ∀ j : GPR, j ≠ .rax → j ≠ .r9 → x.regs.get j = origin.regs.get j := by
    intro j noA noI
    rw [← h.kept j noA noI]
    cases j <;> first | rfl | contradiction
  have jump : x.rip + 2 + (-17) = a.b.entry + BitVec.ofNat 64 (byteOffset k) := by
    rw [p4]
    cases k <;> simp only [BitVec.add_assoc] <;> rfl
  have canon : canonical (a.b.entry + BitVec.ofNat 64 (byteOffset k)) = true :=
    (e.executable _ (g.site (d := byteOffset k) (by rw [size os];cases k <;> decide))).2
  refine ⟨_,.block route (byteScope k e seg hi),?_⟩
  unfold byte4
  rw [taken]
  by_cases again : i+1 < (window k wire).length <;>
    simp only [again,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · rw [jump,Cpu.setRipChecked,if_pos canon]
    exact ⟨f.sameMem rfl,h.live,by rw [bytePC,if_pos again],h.sp,h.src,h.len,inc,same,h.ambient,done⟩
  · refine ⟨f.sameMem rfl,h.live,?_,h.sp,h.src,h.len,inc,same,h.ambient,done⟩
    change x.rip + 2 = _
    rw [bytePC,if_neg again,p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl

end Quic.FrameAck.X86_64

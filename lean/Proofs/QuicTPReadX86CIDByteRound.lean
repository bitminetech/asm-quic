import Proofs.QuicTPReadX86CIDByteState

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem cidByteRound {k : Identity} {origin : Cpu} (e : Loaded l a)
    (c : Children Cpu) (seg : Segment a.b (bytes origin.mem) cur last wire)
    (hi : i < wire.length) (h : CIDByteAt a k origin s cur wire i) :
    ∃ t, Route engine os.profile a.b c ((cidByteLog k os.profile a.b cur i).map Observation.step) s t ∧
      CIDByteAt a k origin t cur wire (i+1) := by
  let u := cidByte0 s
  let v := cidByte1 u
  let w := cidByte2 v
  let x := cidByte3 w
  have g := e.geometry
  have here := seg.transfer g h.filled.change
  have src : s.regs.r12 + s.regs.r9 = relativeAddress cur i := by rw [h.src,h.index];rfl
  have dst : u.regs.rdi + u.regs.r9 = relativeAddress (a.b.slot os.profile) i := by
    change s.regs.rdi + s.regs.r9 = _
    rw [h.slot,h.index];rfl
  have p0 := h.pc
  rw [cidBytePC,if_pos hi] at p0
  have r0 := cidBytePath0 k e h.frame h.live p0
  have p1 : u.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 4) := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have r1 := cidBytePath1 k (s := u) e (h.frame.sameMem rfl) h.live p1
  have data : (Value.trunc .b u.regs.rax).setWidth 8 = wire[i].toBitVec := by
    refine (loadLow s.mem (s.regs.r12+s.regs.r9) s.regs.rax).trans ?_
    rw [src,← (here.atIndex hi).2,show bytes s.mem (relativeAddress cur i).toNat = UInt8.ofBitVec (s.mem.read (relativeAddress cur i)) from Quic.StreamAdvance.X86_64.bytes_address _ _]
  have store : v.mem = s.mem.write (relativeAddress (a.b.slot os.profile) i) wire[i].toBitVec := by
    rw [← data,← dst];rfl
  obtain ⟨f,done⟩ := fillCIDByte (origin := origin) (t := v) g h.frame h.filled hi store
  have p2 : v.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 8) := by
    change u.rip + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := cidBytePath2 k e f h.live p2
  have p3 : w.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 11) := by
    change v.rip + 3 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := cidBytePath3 k (s := w) e (f.sameMem rfl) h.live p3
  have p4 : x.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 14) := by
    change w.rip + 3 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r4 := cidBytePath4 k (s := x) e (f.sameMem rfl) h.live p4
  have route : Path engine os.profile a.b (cidByteLog k os.profile a.b cur i) s (cidByte4 x) := by
    have steps := r0.append (r1.append (r2.append (r3.append r4)))
    simp [observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal,Size.bytes,
      p0,p1,p2,p3,p4] at steps
    unfold cidByteLog
    rw [← src,← dst]
    exact steps
  have inc : x.regs.r9 = BitVec.ofNat 64 (i+1) := by
    change s.regs.r9 + 1 = _
    rw [h.index,(nextCIDIndex h.filled.limit hi).1]
  have taken : Cc.b.eval x.flags = decide (i+1 < wire.length) := by
    change (Flags.sub .q (s.regs.r9+1) s.regs.r8 w.flags).cf = _
    rw [h.index,h.len]
    simp only [Flags.sub,Flags.fromResult,Flags.subCF,Value.uval,Value.trunc_q]
    exact decide_eq_decide.mpr (nextCIDIndex h.filled.limit hi).2
  have same : ∀ j : GPR, j ≠ .rax → j ≠ .r9 → x.regs.get j = origin.regs.get j := by
    intro j noA noI
    rw [← h.kept j noA noI]
    cases j <;> first | rfl | contradiction
  have jump : x.rip + 2 + (-16) = a.b.entry + BitVec.ofNat 64 (cidByteOffset k) := by
    rw [p4]
    cases k <;> simp only [BitVec.add_assoc] <;> rfl
  have canon : canonical (a.b.entry + BitVec.ofNat 64 (cidByteOffset k)) = true :=
    (e.executable _ (g.site (d := cidByteOffset k) (by rw [size os];cases k <;> decide))).2
  refine ⟨_,.block route (cidByteScope k e seg h.filled.limit hi),?_⟩
  unfold cidByte4
  rw [taken]
  by_cases again : i+1 < wire.length <;>
    simp only [again,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  · rw [jump,Cpu.setRipChecked,if_pos canon]
    exact ⟨f.sameMem rfl,h.live,by rw [cidBytePC,if_pos again],h.sp,h.src,h.slot,h.len,inc,same,h.ambient,done⟩
  · refine ⟨f.sameMem rfl,h.live,?_,h.sp,h.src,h.slot,h.len,inc,same,h.ambient,done⟩
    change x.rip + 2 = _
    rw [cidBytePC,if_neg again,p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl

end Quic.TPRead.X86_64

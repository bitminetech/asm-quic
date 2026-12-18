import Proofs.QuicFrameCloseX86Status

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat)
set_option linter.unusedSimpArgs false

theorem short_pc (e : Loaded load a) : canonical (a.b.entry + 86) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 86) (by change 86 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

theorem slot0 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 0 = frameBase p + 0 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 0) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

theorem slot1 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 1 = frameBase p + 8 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 1) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

theorem slot2 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 2 = frameBase p + 16 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 2) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

theorem slot3 (p : Buffers) (os : OS) :
    (p.args os.profile).slot 3 = frameBase p + 24 := by
  change p.output os.profile + BitVec.ofNat 64 (8 * 3) = _
  unfold Buffers.output
  rw [← frame_eq p os,BitVec.add_assoc]
  cases os <;> rfl

def checkLengthLog (p : Buffers) : List Event :=
  [⟨p.entry + 32, 5, [(.read,p.request + 8,8)]⟩,
   ⟨p.entry + 37, 5, [(.read,frameBase p + 24,8)]⟩,
   ⟨p.entry + 42, 5, [(.read,frameBase p + 16,8)]⟩,
   ⟨p.entry + 47, 2, []⟩]

theorem checkLength (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 32)
    {afterLen count : Address}
    (endPos : wordAt (bytes s.mem) ((a.b.args os.profile).slot 3) = afterLen)
    (reason : wordAt (bytes s.mem) ((a.b.args os.profile).slot 2) = count) :
    ∃ t, Runs a (checkLengthLog (buffers a)) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat then 86 else 49) := by
  have g := e.geometry
  have hit : inside a.b.input (a.b.request+8) 8 :=
    inside_offset g.event (d := 8) (by change 8 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have stop := (decoderWords g c.view e.input).2
  have pos := resultWord g (j := 3) (by decide)
  have len := resultWord g (j := 2) (by decide)
  rw [slot3 a.b os] at pos endPos
  rw [slot2 a.b os] at len reason
  have p12 := c.atPC (off := 32) pc
  let u13 := op498b442408 s
  have r12 := site12 e p12
  have p13 : At a u13 37 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := op482b442418 u13
  have r13 := site13 e p13
  have p14 : At a u14 42 := by
    refine ⟨?_,c.live,c.frame⟩
    change u13.rip + 5 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := op483b442410 u14
  have r14 := site14 e p14
  have p15 : At a u15 47 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.rip + 5 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have r15 := site15 e p15
  have diff : u14.regs.rax = BitVec.ofNat 64 a.b.stop - afterLen := by
    change s.mem.readSize .q (s.regs.r12+8) - s.mem.readSize .q (s.regs.rsp+24) = _
    rw [c.request,c.sp,read_word _ _ fit,stop,read_word _ _ pos.fit,endPos]
  have reasonVal : u14.mem.readSize .q (u14.regs.rsp+16) = count := by
    change s.mem.readSize .q (s.regs.rsp+16) = _
    rw [c.sp,read_word _ _ len.fit,reason]
  have bit : Cc.b.eval u15.flags = decide ((BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat) := by
    change Cc.b.eval (Flags.sub .q u14.regs.rax (u14.mem.readSize .q (u14.regs.rsp+16)) u14.flags) = _
    rw [Quic.RxLimits.X86_64.cmp_b,diff,reasonVal]
    rfl
  have sp13 : u13.regs.rsp = frameBase a.b := c.sp
  have sp14 : u14.regs.rsp = frameBase a.b := c.sp
  have path := (((r12.append r13).append r14).append r15)
  let dest := if (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat then 86 else 49
  let t := {u15 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,rfl⟩
  have eq : op7225 u15 = t := by
    unfold op7225 t dest
    rw [bit,p15.pc]
    simp only [decide_eq_true_eq]
    by_cases h : (BitVec.ofNat 64 a.b.stop - afterLen).toNat < count.toNat
    · have dst : (buffers a).entry + BitVec.ofNat 64 47 + 2 + 37 =
          a.b.entry + 86 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,short_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p12.pc,p13.pc,p14.pc,p15.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.request,sp13,sp14] at path
  exact path

end Quic.FrameClose.X86_64

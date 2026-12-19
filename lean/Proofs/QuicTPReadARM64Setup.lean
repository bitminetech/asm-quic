import Proofs.QuicTPReadARM64SetupLog

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

structure Prepared (a : Invocation os) (k : ReadKind) (s t : Arm64.State)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.status = .Running
  pc : t.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k)
  sp : t.sp = a.b.fp os.profile
  src : reg t 0 = cur
  slot : reg t 4 = a.b.slot os.profile
  len : reg t 3 = count wire
  index : reg t 5 = 0
  kept : ∀ j : BitVec 5, j ≠ 3 → j ≠ 4 → j ≠ 5 → t.regs.read j = s.regs.read j
  ambient : t.vregs = s.vregs
  args : Arguments os.profile a.b (bytes s.mem) (bytes t.mem) cur last wire

theorem setup (k : ReadKind) (e : Loaded l a) (c : Children Arm64.State)
    (seg : Segment a.b (bytes s.mem) cur last wire)
    (f2 : Framed a s) (live2 : s.status = .Running)
    (p2 : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 8))
    (sp2 : s.sp = a.b.fp os.profile)
    (src : reg s 0 = cur) (bound : reg s 1 = last) :
    ∃ t, Route engine os.profile a.b c ((capLog k os.profile a.b).map Observation.step) s t ∧
      Prepared a k s t cur last wire := by
  have g := e.geometry
  have slot : a.b.fp os.profile + 96 = a.b.slot os.profile := by cases os <;> rfl
  have dst2 : s.sp + 128 = arg os.profile a.b 32 := by
    rw [sp2,arg,← slot]
    change _ = a.b.fp os.profile + 96 + 32
    rw [BitVec.add_assoc];rfl
  have ok2 := g.argWrite (i := 32) (by decide)
  have al2 : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp2]
    exact g.fp_aligned
  let u3 := read2 s
  have r2 := readPath2 k (s := s) e f2 live2 p2 al2
    (Framed.write e f2 _ _ (by rw [dst2]; exact ok2))
  have p3 : u3.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 12) := by
    change s.pc + 4 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live3 : u3.status = .Running := live2
  have sp3 : u3.sp = a.b.fp os.profile := sp2
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := cur) ok2
    (by rw [← dst2,← src];rfl)
  let u4 := read3 u3
  have r3 := readPath3 k (s := u3) e f3 live3 p3
  have p4 : u4.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 16) := by
    change u3.pc + 4 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live4 : u4.status = .Running := live3
  have sp4 : u4.sp = a.b.fp os.profile := sp3
  have f4 : Framed a u4 := f3
  let u5 := read4 u4
  have r4 := readPath4 k (s := u4) e f4 live4 p4
  have p5 : u5.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 20) := by
    change u4.pc + 4 = _
    rw [p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live5 : u5.status = .Running := live4
  have sp5 : u5.sp = a.b.fp os.profile := sp4
  have f5 : Framed a u5 := f4
  let u6 := read5 u5
  have r5 := readPath5 k (s := u5) e f5 live5 p5
  have p6 : u6.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 24) := by
    change u5.pc + 4 = _
    rw [p5];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live6 : u6.status = .Running := live5
  have sp6 : u6.sp = a.b.fp os.profile := sp5
  have f6 : Framed a u6 := f5
  let u7 := read6 u6
  have r6 := readPath6 k (s := u6) e f6 live6 p6
  have p7 : u7.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 28) := by
    change u6.pc + 4 = _
    rw [p6];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live7 : u7.status = .Running := live6
  have sp7 : u7.sp = a.b.fp os.profile := sp6
  have f7 : Framed a u7 := f6
  have num : reg u7 3 = count wire := by
    change (if ConditionHolds .LS (AddWithCarry64 (reg s 1-reg s 0) (~~~8#64) true).2 then reg s 1-reg s 0 else 8) = _
    rw [src,bound]
    exact selected seg
  have dst7 : u7.sp + 104 = arg os.profile a.b 8 := by
    rw [sp7,arg,← slot]
    change _ = a.b.fp os.profile + 96 + 8
    rw [BitVec.add_assoc];rfl
  have ok7 := g.argWrite (i := 8) (by decide)
  have al7 : u7.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp7]
    exact g.fp_aligned
  let u8 := read7 u7
  have r7 := readPath7 k (s := u7) e f7 live7 p7 al7
    (Framed.write e f7 _ _ (by rw [dst7]; exact ok7))
  have p8 : u8.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 32) := by
    change u7.pc + 4 = _
    rw [p7];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live8 : u8.status = .Running := live7
  have sp8 : u8.sp = a.b.fp os.profile := sp7
  obtain ⟨f8,m7⟩ := store_at e f7 (t := u8) (w := (count wire)) ok7
    (by rw [← dst7,← num];rfl)
  let u9 := read8 u8
  have r8 := readPath8 k (s := u8) e f8 live8 p8
  have p9 : u9.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 36) := by
    change u8.pc + 4 = _
    rw [p8];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live9 : u9.status = .Running := live8
  have sp9 : u9.sp = a.b.fp os.profile := sp8
  have f9 : Framed a u9 := f8
  let u10 := read9 u9
  have r9 := readPath9 k (s := u9) e f9 live9 p9
  have p10 : u10.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 40) := by
    change u9.pc + 4 = _
    rw [p9];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live10 : u10.status = .Running := live9
  have sp10 : u10.sp = a.b.fp os.profile := sp9
  have f10 : Framed a u10 := f9
  have path : Path engine os.profile a.b (capLog k os.profile a.b) s u10 := by
    have steps := r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9)))))))
    unfold capLog
    rw [← dst2,← dst7]
    cases k <;> exact steps
  have stack : os.profile.stack ≠ 8 := by cases os <;> decide
  have args : Arguments os.profile a.b (bytes s.mem) (bytes u10.mem) cur last wire := by
    apply Arguments.prepare (u := bytes u3.mem) g m2
    · rw [if_neg stack]
    · exact m7
  have finish : readOffset k + 40 = byteOffset k := by cases k <;> rfl
  rw [finish] at p10
  refine ⟨_,.block path (capScope k e),f10,live10,p10,sp10,src,?_, num,rfl,?_,rfl,args⟩
  · change u8.sp + 96 = _
    rw [sp8,slot]
  · intro j a b d
    simp only [u10,u9,u8,u7,u6,u5,u4,u3,read9,read8,read7,read6,read5,read4,read3,read2,
      RegFile.read,RegFile.write,if_neg a,if_neg b,if_neg d]

end Quic.TPRead.ARM64

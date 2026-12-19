import Proofs.QuicTPReadX86SetupLog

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

structure Prepared (a : Invocation os) (k : ReadKind) (s t : Cpu)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.ms = none
  pc : t.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k)
  sp : t.regs.rsp = a.b.fp os.profile
  src : t.regs.rdi = cur
  len : t.regs.r8 = count wire
  index : t.regs.r9 = 0
  kept : ∀ j : GPR, j ∉ [.rcx,.r8,.r9] → t.regs.get j = s.regs.get j
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  args : Arguments os.profile a.b (bytes s.mem) (bytes t.mem) cur last wire

theorem setup (k : ReadKind) (e : Loaded l a) (c : Children Cpu)
    (seg : Segment a.b (bytes s.mem) cur last wire)
    (f2 : Framed a s) (live2 : s.ms = none)
    (p2 : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 5))
    (sp2 : s.regs.rsp = a.b.fp os.profile)
    (src : s.regs.rdi = cur) (bound : s.regs.rsi = last) :
    ∃ t, Route engine os.profile a.b c ((capLog k os.profile a.b).map Observation.step) s t ∧
      Prepared a k s t cur last wire := by
  have g := e.geometry
  have slot : a.b.fp os.profile + 32 = a.b.slot os.profile := by cases os <;> rfl
  have dst2 : s.regs.rsp + 64 = arg os.profile a.b 32 := by
    rw [sp2,arg,← slot]
    change _ = a.b.fp os.profile + 32 + 32
    rw [BitVec.add_assoc];rfl
  have ok2 := g.argWrite (i := 32) (by decide)
  let u3 := read2 s
  have r2 := readPath2 k (s := s) e f2 live2 p2
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 10) := by
    change s.rip + 5 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live3 : u3.ms = none := live2
  have sp3 : u3.regs.rsp = a.b.fp os.profile := sp2
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := cur) ok2
    (by rw [← dst2,← src];rfl)
  have dst3 : u3.regs.rsp + 72 = arg os.profile a.b 40 := by
    rw [sp3,arg,← slot]
    change _ = a.b.fp os.profile + 32 + 40
    rw [BitVec.add_assoc];rfl
  have ok3 := g.argWrite (i := 40) (by decide)
  let u4 := read3 u3
  have r3 := readPath3 k (s := u3) e f3 live3 p3
  have p4 : u4.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 15) := by
    change u3.rip + 5 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live4 : u4.ms = none := live3
  have sp4 : u4.regs.rsp = a.b.fp os.profile := sp3
  obtain ⟨f4,m3⟩ := store_at e f3 (t := u4) (w := last) ok3
    (by rw [← dst3,← bound];rfl)
  let u5 := read4 u4
  have r4 := readPath4 k (s := u4) e f4 live4 p4
  have p5 : u5.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 18) := by
    change u4.rip + 3 = _
    rw [p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live5 : u5.ms = none := live4
  have sp5 : u5.regs.rsp = a.b.fp os.profile := sp4
  have f5 : Framed a u5 := f4.sameMem rfl
  let u6 := read5 u5
  have r5 := readPath5 k (s := u5) e f5 live5 p5
  have p6 : u6.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 21) := by
    change u5.rip + 3 = _
    rw [p5];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live6 : u6.ms = none := live5
  have sp6 : u6.regs.rsp = a.b.fp os.profile := sp5
  have f6 : Framed a u6 := f5.sameMem rfl
  let u7 := read6 u6
  have r6 := readPath6 k (s := u6) e f6 live6 p6
  have p7 : u7.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 26) := by
    change u6.rip + 5 = _
    rw [p6];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live7 : u7.ms = none := live6
  have sp7 : u7.regs.rsp = a.b.fp os.profile := sp6
  have f7 : Framed a u7 := f6.sameMem rfl
  let u8 := read7 u7
  have r7 := readPath7 k (s := u7) e f7 live7 p7
  have p8 : u8.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 29) := by
    change u7.rip + 3 = _
    rw [p7];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live8 : u8.ms = none := live7
  have sp8 : u8.regs.rsp = a.b.fp os.profile := sp7
  have f8 : Framed a u8 := f7.sameMem rfl
  let u9 := read8 u8
  have r8 := readPath8 k (s := u8) e f8 live8 p8
  have p9 : u9.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 33) := by
    change u8.rip + 4 = _
    rw [p8];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live9 : u9.ms = none := live8
  have sp9 : u9.regs.rsp = a.b.fp os.profile := sp8
  have f9 : Framed a u9 := f8.sameMem rfl
  have num : u9.regs.r8 = count wire := by
    change (if Cc.a.eval (Flags.sub .q (s.regs.rsi-s.regs.rdi) 8 u7.flags) then 8 else s.regs.rsi-s.regs.rdi) = _
    rw [src,bound]
    exact selected seg _
  have dst9 : u9.regs.rsp + 40 = arg os.profile a.b 8 := by
    rw [sp9,arg,← slot]
    change _ = a.b.fp os.profile + 32 + 8
    rw [BitVec.add_assoc];rfl
  have ok9 := g.argWrite (i := 8) (by decide)
  let u10 := read9 u9
  have r9 := readPath9 k (s := u9) e f9 live9 p9
  have p10 : u10.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 38) := by
    change u9.rip + 5 = _
    rw [p9];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live10 : u10.ms = none := live9
  have sp10 : u10.regs.rsp = a.b.fp os.profile := sp9
  obtain ⟨f10,m9⟩ := store_at e f9 (t := u10) (w := (count wire)) ok9
    (by rw [← dst9,← num];rfl)
  let u11 := read10 u10
  have r10 := readPath10 k (s := u10) e f10 live10 p10
  have p11 : u11.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 41) := by
    change u10.rip + 3 = _
    rw [p10];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have live11 : u11.ms = none := live10
  have sp11 : u11.regs.rsp = a.b.fp os.profile := sp10
  have f11 : Framed a u11 := f10.sameMem rfl
  have path : Path engine os.profile a.b (capLog k os.profile a.b) s u11 := by
    have steps := r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10))))))))
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,
      p2,p3,p4,p5,p6,p7,p8,p9,p10] at steps
    unfold capLog
    rw [← dst2,← dst3,← dst9]
    exact steps
  have stack : os.profile.stack = 8 := by cases os <;> decide
  have args : Arguments os.profile a.b (bytes s.mem) (bytes u11.mem) cur last wire := by
    apply Arguments.prepare (u := bytes u4.mem) g m2
    · rw [if_pos stack];exact m3
    · exact m9
  have finish : readOffset k + 41 = byteOffset k := by cases k <;> rfl
  rw [finish] at p11
  refine ⟨_,.block path (capScope k e),f11,live11,p11,sp11,src,num,rfl,?_,rfl,args⟩
  intro j ok
  cases j <;> first | rfl | simp at ok

end Quic.TPRead.X86_64

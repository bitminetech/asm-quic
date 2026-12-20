import Proofs.QuicOnClientHelloPair
import Proofs.QuicOnClientHelloX86WordScope

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)

theorem stagePair (k : Field) (e : Loaded l a) (c : Children Cpu)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.ms = none) (sp : s.regs.rsp = a.b.fp os.profile)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : s.regs.rdi = cur) (stop : s.regs.rsi = a.b.stop)
    (input : Span a.b (bytes s.mem) cur (hi::lo::xs)) :
    ∃ t, Route engine os.profile a.b c (((prepareLog k os.profile a.b cur).take 7).map Observation.step) s t ∧
      Framed a t ∧ t.ms = none ∧ t.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 32) ∧
      Prepared os.profile a.b (bytes s.mem) (bytes t.mem) cur hi lo ∧
      (∀ i : GPR, i ≠ .rax → t.regs.get i = s.regs.get i) ∧
      Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
  have g := e.geometry
  obtain ⟨⟨read0,hit0,byte0⟩,⟨read1,hit1,byte1⟩⟩ := input.pair
  have p0 : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 0) := pc
  have f0 := f
  let u1 := prep0 s
  have addr0 : (s.regs.rsp+56) = slot os.profile a.b 24 := by
    change (s.regs.rsp+56) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have ok0 := g.slotWord (i := 24) (by cases os <;> decide)
  have r0 := at_prep0 k (s := s) e f0 live p0
  obtain ⟨f1,m0⟩ := store_at e f0 (t := u1) (w := cur) ok0
    (by rw [← addr0,← start];rfl)
  have p1 : u1.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 5) := by
    change s.rip + 5 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u2 := prep5 u1
  have addr1 : (u1.regs.rsp+64) = slot os.profile a.b 32 := by
    change (s.regs.rsp+64) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have ok1 := g.slotWord (i := 32) (by cases os <;> decide)
  have r1 := at_prep5 k (s := u1) e f1 live p1
  obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := a.b.stop) ok1
    (by rw [← addr1,← stop];rfl)
  have stash : Stashed os.profile a.b (bytes s.mem) (bytes u2.mem) cur :=
    Stashed.pair g (by cases os <;> rfl) m0 m1
  have p2 : u2.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 10) := by
    change u1.rip + 5 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u3 := prep10 u2
  have addr2 : u2.regs.rdi = cur := by
    change s.regs.rdi = _
    rw [start]
  have r2 := at_prep10 k (s := u2) e f2 live p2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 12) := by
    change u2.rip + 2 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u4 := prep12 u3
  have addr3 : (u3.regs.rsp+32) = slot os.profile a.b 0 := by
    change (s.regs.rsp+32) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have r3 := at_prep12 k (s := u3) e f3 live p3
  have input0 : bytes u2.mem cur.toNat = hi := by
    rw [stash.changed.input g (decoderFit _) hit0,byte0]
  have data0 : (Value.trunc .b u3.regs.rax).setWidth 8 = hi.toBitVec := by
    refine (loadLow u2.mem u2.regs.rdi u2.regs.rax).trans ?_
    rw [addr2,← input0,
      show bytes u2.mem cur.toNat = UInt8.ofBitVec (u2.mem.read cur) from
        Quic.StreamAdvance.X86_64.bytes_address _ _]
  obtain ⟨f4,mFirst⟩ := storeOctet (t := u4) (x := hi) f3
    (g.slotByte (i := 0) (by decide)) (by rw [← data0,← addr3];rfl)
  have p4 : u4.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 16) := by
    change u3.rip + 4 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u5 := prep16 u4
  have addr4 : (u4.regs.rdi+1) = (cur+1) := by
    change (s.regs.rdi+1) = _
    rw [start]
  have r4 := at_prep16 k (s := u4) e f4 live p4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 19) := by
    change u4.rip + 3 = _
    rw [p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u6 := prep19 u5
  have addr5 : (u5.regs.rsp+33) = slot os.profile a.b 1 := by
    change (s.regs.rsp+33) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have r5 := at_prep19 k (s := u5) e f5 live p5
  have input1 : bytes u4.mem (cur+1).toNat = lo := by
    rw [(stash.copyFirst g mFirst).input g (decoderFit _) hit1,byte1]
  have data1 : (Value.trunc .b u5.regs.rax).setWidth 8 = lo.toBitVec := by
    refine (loadLow u4.mem (u4.regs.rdi+1) u4.regs.rax).trans ?_
    rw [addr4,← input1,
      show bytes u4.mem (cur+1).toNat = UInt8.ofBitVec (u4.mem.read (cur+1)) from
        Quic.StreamAdvance.X86_64.bytes_address _ _]
  obtain ⟨f6,mSecond⟩ := storeOctet (t := u6) (x := lo) f5
    (g.slotByte (i := 1) (by decide)) (by rw [← data1,← addr5];rfl)
  have p6 : u6.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 23) := by
    change u5.rip + 4 = _
    rw [p5];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u7 := prep23 u6
  have addr6 : (u6.regs.rsp+40) = slot os.profile a.b 8 := by
    change (s.regs.rsp+40) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.X86_64.OS.profile]
  have ok6 := g.slotWord (i := 8) (by cases os <;> decide)
  have r6 := at_prep23 k (s := u6) e f6 live p6
  obtain ⟨f7,m6⟩ := store_at e f6 (t := u7) (w := 2) ok6
    (by rw [← addr6];rfl)
  have p7 : u7.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 32) := by
    change u6.rip + 9 = _
    rw [p6];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b ((prepareLog k os.profile a.b cur).take 7) s u7 := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6)))))
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1,p2,p3,p4,p5,p6] at steps
    unfold prepareLog
    rw [← addr6,← addr5,← addr4,← addr3,← addr2,← addr1,← addr0]
    exact steps
  have scope : Scoped os.profile a.b ((prepareLog k os.profile a.b cur).take 7) :=
    fun ev he => prepareScope k e read0 read1 ev (List.mem_of_mem_take he)
  refine ⟨u7,.block path scope,f7,live,p7,stash.prepare g mFirst mSecond m6,?_,rfl⟩
  intro i ne
  cases i <;> first | rfl | contradiction

end Quic.OnClientHello.X86_64

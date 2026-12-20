import Proofs.QuicOnClientHelloPair
import Proofs.QuicOnClientHelloARM64WordScope

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)

theorem stagePair (k : Field) (e : Loaded l a) (c : Children Arm64.State)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (f : Framed a s) (live : s.status = .Running) (sp : s.sp = a.b.fp os.profile)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k))
    (start : reg s 0 = cur)
    (input : Span a.b (bytes s.mem) cur (hi::lo::xs)) :
    ∃ t, Route engine os.profile a.b c (((prepareLog k os.profile a.b cur).take 7).map Observation.step) s t ∧
      Framed a t ∧ t.status = .Running ∧ t.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 28) ∧
      Prepared os.profile a.b (bytes s.mem) (bytes t.mem) cur hi lo ∧
      t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ i : BitVec 5, i ≠ 3 → t.regs.read i = s.regs.read i) := by
  have g := e.geometry
  obtain ⟨⟨read0,hit0,byte0⟩,⟨read1,hit1,byte1⟩⟩ := input.pair
  have p0 : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 0) := pc
  have f0 := f
  have aligned : s.spAligned = true := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [sp];exact g.fp_aligned)
  let u1 := prep0 s
  have addr0 : (s.sp+24) = slot os.profile a.b 24 := by
    change (s.sp+24) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have ok0 := g.slotWord (i := 24) (by cases os <;> decide)
  have r0 := at_prep0 k (s := s) e f0 live p0 aligned
    (by rw [addr0]; exact Framed.write e f0 _ _ ok0)
  obtain ⟨f1,m0⟩ := store_at e f0 (t := u1) (w := cur) ok0
    (by rw [← addr0,← start];rfl)
  have stash : Stashed os.profile a.b (bytes s.mem) (bytes u1.mem) cur :=
    Stashed.single g (by cases os <;> rfl) m0
  have p1 : u1.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 4) := by
    change s.pc + 4 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u2 := prep4 u1
  have addr1 : reg u1 0 = cur := by
    change reg s 0 = _
    rw [start]
  have r1 := at_prep4 k (s := u1) e f1 live p1 (by rw [addr1]; exact Framed.read e f1 _ _ (.inr (.inl read0)))
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 8) := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u3 := prep8 u2
  have addr2 : u2.sp = slot os.profile a.b 0 := by
    change s.sp = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have r2 := at_prep8 k (s := u2) e f2 live p2 aligned
    (by rw [addr2]; exact Framed.write e f2 _ _ (.inr (.inl (g.slotInside (i := 0) (by cases os <;> decide) (by decide)))))
  have input0 : bytes u1.mem cur.toNat = hi := by
    rw [stash.changed.input g (decoderFit _) hit0,byte0]
  have data0 : (reg u2 3).setWidth 8 = hi.toBitVec := by
    change ((u1.mem.read8 (reg u1 0)).setWidth 64).setWidth 8 = _
    rw [addr1,← input0,
      show bytes u1.mem cur.toNat = UInt8.ofBitVec (u1.mem.read8 cur) from
        Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  obtain ⟨f3,mFirst⟩ := storeOctet (t := u3) (x := hi) f2
    (g.slotByte (i := 0) (by decide)) (by rw [← data0,← addr2];rfl)
  have p3 : u3.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 12) := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u4 := prep12 u3
  have addr3 : (reg u3 0+1) = (cur+1) := by
    change (reg s 0+1) = _
    rw [start]
  have r3 := at_prep12 k (s := u3) e f3 live p3 (by rw [addr3]; exact Framed.read e f3 _ _ (.inr (.inl read1)))
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 16) := by
    change u3.pc + 4 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u5 := prep16 u4
  have addr4 : (u4.sp+1) = slot os.profile a.b 1 := by
    change (s.sp+1) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have r4 := at_prep16 k (s := u4) e f4 live p4 aligned
    (by rw [addr4]; exact Framed.write e f4 _ _ (.inr (.inl (g.slotInside (i := 1) (by cases os <;> decide) (by decide)))))
  have input1 : bytes u3.mem (cur+1).toNat = lo := by
    rw [(stash.copyFirst g mFirst).input g (decoderFit _) hit1,byte1]
  have data1 : (reg u4 3).setWidth 8 = lo.toBitVec := by
    change ((u3.mem.read8 (reg u3 0+1)).setWidth 64).setWidth 8 = _
    rw [addr3,← input1,
      show bytes u3.mem (cur+1).toNat = UInt8.ofBitVec (u3.mem.read8 (cur+1)) from
        Quic.StreamAdvance.ARM64.bytes_address _ _]
    simp
  obtain ⟨f5,mSecond⟩ := storeOctet (t := u5) (x := lo) f4
    (g.slotByte (i := 1) (by decide)) (by rw [← data1,← addr4];rfl)
  have p5 : u5.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 20) := by
    change u4.pc + 4 = _
    rw [p4];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u6 := prep20 u5
  have r5 := at_prep20 k (s := u5) e f5 live p5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 24) := by
    change u5.pc + 4 = _
    rw [p5];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  let u7 := prep24 u6
  have addr6 : (u6.sp+8) = slot os.profile a.b 8 := by
    change (s.sp+8) = _
    rw [sp]; cases os <;> simp [slot,cell,decoderOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have ok6 := g.slotWord (i := 8) (by cases os <;> decide)
  have r6 := at_prep24 k (s := u6) e f6 live p6 aligned
    (by rw [addr6]; exact Framed.write e f6 _ _ ok6)
  obtain ⟨f7,m6⟩ := store_at e f6 (t := u7) (w := 2) ok6
    (by rw [← addr6];rfl)
  have p7 : u7.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 28) := by
    change u6.pc + 4 = _
    rw [p6];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b ((prepareLog k os.profile a.b cur).take 7) s u7 := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6)))))
    unfold prepareLog
    rw [← addr6,← addr4,← addr3,← addr2,← addr1,← addr0]
    cases k <;> exact steps
  have scope : Scoped os.profile a.b ((prepareLog k os.profile a.b cur).take 7) :=
    fun ev he => prepareScope k e read0 read1 ev (List.mem_of_mem_take he)
  refine ⟨u7,.block path scope,f7,live,p7,stash.prepare g mFirst mSecond m6,rfl,rfl,?_⟩
  intro i ne
  simp only [u7,u6,u5,u4,u3,u2,u1,prep24,prep20,prep16,prep12,prep8,prep4,prep0,
    Arm64.RegFile.read,Arm64.RegFile.write,if_neg ne]

end Quic.OnClientHello.ARM64

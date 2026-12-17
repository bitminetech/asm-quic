import Proofs.QuicWinsockARM64Native

namespace Quic.Winsock.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {k : Service} {p : Key} {s t u : State} {es : List Event}

def startupEntry (s : State) : State :=
  startup8 (startup7 (startup6 (startup5 (startup4 (startup3 (startup2 (startup1 (startup0 s))))))))

theorem spillRooms (g : Geometry .arm k p) :
    inside (p.stack .arm k) (p.sp-16) 8 ∧ inside (p.stack .arm k) (p.sp-16+8) 8 := by
  obtain ⟨lo,hi⟩ := g.spill
  have max := g.stackValid
  have eq : (p.sp-16+8).toNat = (p.sp-16).toNat+8 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.sp-16).toNat + 8 < 2^64
      unfold Region.Valid at max
      omega
  unfold inside
  rw [eq]
  omega

theorem pushed (e : Loaded k l p s) : Frame k p s.mem (startup0 s).mem := by
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  simp only [startup0,e.sp]
  exact MemoryFrame.trans
    (MemoryFrame.word _ _ _ (fun _ lt => .inl (offset_in e.geometry.stackValid lo lt)))
    (MemoryFrame.word _ _ _ (fun _ lt => .inl (offset_in e.geometry.stackValid hi lt)))

theorem startupMemory (e : Loaded .startup l p s) : Frame .startup p s.mem (startupEntry s).mem :=
  pushed e

theorem startupHead (e : Loaded .startup l p s) :
    Segment (engine .startup p) p s (leadPlan p .arm .startup) (startupEntry s) ∧
      (startupEntry s).pc = p.api := by
  let f := p.frame .arm .startup
  let t1 := startup0 s
  let t2 := startup1 t1
  let t3 := startup2 t2
  let t4 := startup3 t3
  let t5 := startup4 t4
  let t6 := startup5 t5
  let t7 := startup6 t6
  let t8 := startup7 t7
  let t9 := startup8 t8
  have dest : plus p.entry 20 + 0x10dc = p.stub := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001cbc0#64+l.slide)+20 + 0x10dc = 0x14001dcb0#64+l.slide
    bv_omega
  have fm := pushed e
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  have ga := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [e.sp];exact e.geometry.align)
  have w1 := e.stackWrite _ _ lo
  have w2 := e.stackWrite _ _ hi
  rw [← e.sp] at w1 w2
  have pc0 : s.pc = plus p.entry 0 := by
    simpa [plus] using e.pc
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) = ⟨plus p.entry 0,4,[(.write,p.sp - 16,16)]⟩ := by
    simp [observe,State.readReg64,pc0,BitVec.sub_eq_add_neg,e.sp]
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .SUB .sp .sp 416 false) = ⟨plus p.entry 8,4,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W32 .MOVZ (.gpr 0) 514 0) = ⟨plus p.entry 12,4,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) = ⟨plus p.entry 16,4,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.bl 0x10dc) = ⟨plus p.entry 20,4,[]⟩ := by
    simp only [observe,pc5]
  have pc6 : t6.pc = p.stub := by
    change t5.pc + 0x10dc = _
    rw [pc5];exact dest
  have ev6 : observe t6 (.adr true (.gpr 16) 4096) = ⟨plus p.stub 0,4,[]⟩ := by
    simp only [observe,pc6];simp [plus]
  have pc7 : t7.pc = plus p.stub 4 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus]
  have slot : reg t7 16 + 0xc08 = p.slot := by
    change (t6.pc &&& 0xfffffffffffff000#64)+4096+0xc08 = _
    rw [pc6];exact thunkAddress e
  have slotRead : t7.mem.canRead (reg t7 16 + 0xc08) 8 = true := by
    rw [slot];exact fm.readable _ _ e.slot
  have ev7 : observe t7 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0xc08)) = ⟨plus p.stub 4,4,[(.read,p.slot,8)]⟩ := by
    change (⟨t7.pc,4,[(.read,reg t7 16+0xc08,8)]⟩ : Event) = _
    rw [pc7,slot]
  have pc8 : t8.pc = plus p.stub 8 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.br (.gpr 16)) = ⟨plus p.stub 8,4,[]⟩ := by
    simp only [observe,pc8]
  have api : t9.pc = p.api := by
    change t7.mem.read64 (reg t7 16 + 0xc08) = _
    rw [slot];exact e.slotValue (t := t7) fm
  refine ⟨?_,api⟩
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) (by rfl) pc0 e.live ?_) ev0
  rw [startup0_eq _ s ga w1 w2]
  refine congrStep (bodyStep (t := t1) e fm ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live ?_) ev1
  rw [startup1_eq _ t1]
  refine congrStep (bodyStep (t := t2) e fm ⟨2,by decide⟩
    (.addSubImm .W64 .SUB .sp .sp 416 false) (by rfl) pc2 e.live ?_) ev2
  rw [startup2_eq _ t2]
  refine congrStep (bodyStep (t := t3) e fm ⟨3,by decide⟩
    (.moveWide .W32 .MOVZ (.gpr 0) 514 0) (by rfl) pc3 e.live ?_) ev3
  rw [startup3_eq _ t3]
  refine congrStep (bodyStep (t := t4) e fm ⟨4,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) (by rfl) pc4 e.live ?_) ev4
  rw [startup4_eq _ t4]
  refine congrStep (bodyStep (t := t5) e fm ⟨5,by decide⟩
    (.bl 0x10dc) (by rfl) pc5 e.live ?_) ev5
  rw [startup5_eq _ t5]
  refine congrStep (bridgeStep (t := t6) e fm ⟨0,by decide⟩
    (.adr true (.gpr 16) 4096) (by rfl) (by simpa [plus] using pc6) e.live ?_) ev6
  rw [startup6_eq _ t6]
  refine congrStep (bridgeStep (t := t7) e fm ⟨1,by decide⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0xc08)) (by rfl) pc7 e.live ?_) ev7
  rw [startup7_eq _ t7 slotRead]
  refine congrStep (bridgeStep (t := t8) e fm ⟨2,by decide⟩
    (.br (.gpr 16)) (by rfl) pc8 e.live ?_) ev8
  rw [startup8_eq _ t8]
  exact .stop _ (.inl api)

end Quic.Winsock.ARM64

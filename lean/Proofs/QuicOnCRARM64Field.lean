import Proofs.QuicOnCRARM64Events
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 10500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.DerTime.ARM64 (different unsignedGE unsignedHi)

set_option linter.unusedVariables false

theorem readKind (e : Loaded load a) {other : Bytes} {i z base v k : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072)
    (h2 : two a.b.stop (wire a) other i k)
    (state : Here a (.field i z base v) s) :
    ∃ t, Runs a [⟨a.b.entry + 128, 4, [(.read, ptr a.b (i), 1)]⟩,
      ⟨a.b.entry + 132, 4, []⟩,
      ⟨a.b.entry + 136, 4, []⟩,
      ⟨a.b.entry + 140, 4, [(.read, ptr a.b (i+1), 1)]⟩,
      ⟨a.b.entry + 144, 4, []⟩] s t ∧
      At a t 148 ∧ Fixed a t ∧ Values a t (.field i z base v) ∧
      reg t 5 = BitVec.ofNat 64 k := by
  have p32 : At a s 128 := state.pc
  have f := state.fixed
  obtain ⟨r1,r3,r4,r8,r6⟩ : reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 6 = BitVec.ofNat 64 (i+4) := state.regs
  have boundk := h2.1
  have readk := h2.2.1
  have smallk := pair_small (wire a) i
  rw [readk] at smallk
  have ok32 : i < a.b.stop := by omega
  have src32 : reg s 0 = a.b.packet := f.src
  have adr32 : reg s 0 + reg s 1 = ptr a.b (i) := by
    rw [src32,(show reg s 1 = BitVec.ofNat 64 (i) from r1)]
    rfl
  have r32op := site32 e p32 (by rw [adr32]; exact allow e p32.frame ok32)
  let u33 := op38616805 s
  have p33 : At a u33 132 := by
    refine ⟨?_,by exact p32.live,by exact Framed.extend (t := u33) p32.frame (MemoryFrame.refl _ _)⟩
    change s.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have word32 : reg u33 5 = ((wire a (i)).toBitVec.zeroExtend 64) := by
    change (s.mem.read8 (reg s 0 + reg s 1)).zeroExtend 64 = _
    rw [adr32,getByte e p32.frame ok32]
  have r33op := site33 e p33
  let u34 := opd378dca5 u33
  have p34 : At a u34 136 := by
    refine ⟨?_,by exact p33.live,by exact Framed.extend (t := u34) p33.frame (MemoryFrame.refl _ _)⟩
    change u33.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have word33 : reg u34 5 = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u33 5 <<< 8 = _
    rw [word32]
  have r34op := site34 e p34
  let u35 := op9100042b u34
  have p35 : At a u35 140 := by
    refine ⟨?_,by exact p34.live,by exact Framed.extend (t := u35) p34.frame (MemoryFrame.refl _ _)⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  have word34 : reg u35 11 = BitVec.ofNat 64 (i+1) := by
    change reg u34 1 + BitVec.ofNat 64 (1) = _
    rw [(show reg u34 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok35 : i+1 < a.b.stop := by omega
  have src35 : reg u35 0 = a.b.packet := f.src
  have adr35 : reg u35 0 + reg u35 11 = ptr a.b (i+1) := by
    rw [src35,(show reg u35 11 = BitVec.ofNat 64 (i+1) from word34)]
    rfl
  have r35op := site35 e p35 (by rw [adr35]; exact allow e p35.frame ok35)
  let u36 := op386b6809 u35
  have p36 : At a u36 144 := by
    refine ⟨?_,by exact p35.live,by exact Framed.extend (t := u36) p35.frame (MemoryFrame.refl _ _)⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have word35 : reg u36 9 = ((wire a (i+1)).toBitVec.zeroExtend 64) := by
    change (u35.mem.read8 (reg u35 0 + reg u35 11)).zeroExtend 64 = _
    rw [adr35,getByte e p35.frame ok35]
  have r36op := site36 e p36
  let u37 := op8b0900a5 u36
  have p37 : At a u37 148 := by
    refine ⟨?_,by exact p36.live,by exact Framed.extend (t := u37) p36.frame (MemoryFrame.refl _ _)⟩
    change u36.pc + 4 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  have word36 : reg u37 5 = BitVec.ofNat 64 (k) := by
    change reg u36 5 + reg u36 9 = _
    rw [(show reg u36 5 = ((wire a (i)).toBitVec.zeroExtend 64) <<< 8 from word33),word35]
    exact (assemble (wire a) (i)).trans (congrArg (BitVec.ofNat 64) readk)
  have run := r32op.append (r33op.append (r34op.append (r35op.append r36op)))
  refine ⟨u37,?_,p37,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,r6⟩,word36⟩
  simpa only [observe,List.cons_append,List.nil_append,adr32,adr35] using run

theorem doField (e : Loaded load a) {other : Bytes} {i z base v k d : Nat}
    (h0 : i ≤ 131072)
    (h1 : z ≤ 131072)
    (h2 : two a.b.stop (wire a) other i k)
    (h3 : two a.b.stop (wire a) other (i+2) d) :
    Follow a (.field i z base v) (if z < i+4+d then .reject else .skip i z base v k (i+4+d)) := by
  intro s state
  obtain ⟨u37,prefixRun,p37,f,regs,word36⟩ := readKind (v := v) e h0 h1 h2 state
  obtain ⟨r1,r3,r4,r8,r6⟩ : reg u37 1 = BitVec.ofNat 64 i ∧
    reg u37 3 = BitVec.ofNat 64 z ∧
    reg u37 4 = BitVec.ofNat 64 base ∧
    reg u37 8 = BitVec.ofNat 64 v ∧
    reg u37 6 = BitVec.ofNat 64 (i+4) := regs
  have boundd := h3.1
  have readd := h3.2.1
  have smalld := pair_small (wire a) (i+2)
  rw [readd] at smalld
  have r37op := site37 e p37
  let u38 := op9100082b u37
  have p38 : At a u38 152 := by
    refine ⟨?_,by exact p37.live,by exact Framed.extend (t := u38) p37.frame (MemoryFrame.refl _ _)⟩
    change u37.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have word37 : reg u38 11 = BitVec.ofNat 64 (i+2) := by
    change reg u37 1 + BitVec.ofNat 64 (2) = _
    rw [(show reg u37 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok38 : i+2 < a.b.stop := by omega
  have src38 : reg u38 0 = a.b.packet := f.src
  have adr38 : reg u38 0 + reg u38 11 = ptr a.b (i+2) := by
    rw [src38,(show reg u38 11 = BitVec.ofNat 64 (i+2) from word37)]
    rfl
  have r38op := site38 e p38 (by rw [adr38]; exact allow e p38.frame ok38)
  let u39 := op386b6807 u38
  have p39 : At a u39 156 := by
    refine ⟨?_,by exact p38.live,by exact Framed.extend (t := u39) p38.frame (MemoryFrame.refl _ _)⟩
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have word38 : reg u39 7 = ((wire a (i+2)).toBitVec.zeroExtend 64) := by
    change (u38.mem.read8 (reg u38 0 + reg u38 11)).zeroExtend 64 = _
    rw [adr38,getByte e p38.frame ok38]
  have r39op := site39 e p39
  let u40 := opd378dce7 u39
  have p40 : At a u40 160 := by
    refine ⟨?_,by exact p39.live,by exact Framed.extend (t := u40) p39.frame (MemoryFrame.refl _ _)⟩
    change u39.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have word39 : reg u40 7 = ((wire a (i+2)).toBitVec.zeroExtend 64) <<< 8 := by
    change reg u39 7 <<< 8 = _
    rw [word38]
  have r40op := site40 e p40
  let u41 := op91000c2b u40
  have p41 : At a u41 164 := by
    refine ⟨?_,by exact p40.live,by exact Framed.extend (t := u41) p40.frame (MemoryFrame.refl _ _)⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have word40 : reg u41 11 = BitVec.ofNat 64 (i+3) := by
    change reg u40 1 + BitVec.ofNat 64 (3) = _
    rw [(show reg u40 1 = BitVec.ofNat 64 (i) from r1)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have ok41 : i+3 < a.b.stop := by omega
  have src41 : reg u41 0 = a.b.packet := f.src
  have adr41 : reg u41 0 + reg u41 11 = ptr a.b (i+3) := by
    rw [src41,(show reg u41 11 = BitVec.ofNat 64 (i+3) from word40)]
    rfl
  have r41op := site41 e p41 (by rw [adr41]; exact allow e p41.frame ok41)
  let u42 := op386b6809 u41
  have p42 : At a u42 168 := by
    refine ⟨?_,by exact p41.live,by exact Framed.extend (t := u42) p41.frame (MemoryFrame.refl _ _)⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have word41 : reg u42 9 = ((wire a (i+3)).toBitVec.zeroExtend 64) := by
    change (u41.mem.read8 (reg u41 0 + reg u41 11)).zeroExtend 64 = _
    rw [adr41,getByte e p41.frame ok41]
  have r42op := site42 e p42
  let u43 := op8b0900e7 u42
  have p43 : At a u43 172 := by
    refine ⟨?_,by exact p42.live,by exact Framed.extend (t := u43) p42.frame (MemoryFrame.refl _ _)⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have word42 : reg u43 7 = BitVec.ofNat 64 (d) := by
    change reg u42 7 + reg u42 9 = _
    rw [(show reg u42 7 = ((wire a (i+2)).toBitVec.zeroExtend 64) <<< 8 from word39),word41]
    exact (assemble (wire a) (i+2)).trans (congrArg (BitVec.ofNat 64) readd)
  have r43op := site43 e p43
  let u44 := op8b0700c6 u43
  have p44 : At a u44 176 := by
    refine ⟨?_,by exact p43.live,by exact Framed.extend (t := u44) p43.frame (MemoryFrame.refl _ _)⟩
    change u43.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have word43 : reg u44 6 = BitVec.ofNat 64 (i+4+d) := by
    change reg u43 6 + reg u43 7 = _
    rw [(show reg u43 6 = BitVec.ofNat 64 ((i+4)) from r6),(show reg u43 7 = BitVec.ofNat 64 (d) from word42)]
    simp only [BitVec.ofNat_add] <;> ac_rfl
  have r44op := site44 e p44
  let u45 := opeb0300df u44
  have p45 : At a u45 180 := by
    refine ⟨?_,by exact p44.live,by exact Framed.extend (t := u45) p44.frame (MemoryFrame.refl _ _)⟩
    change u44.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have r45op := site45 e p45
  have run := prefixRun.append (r37op.append (r38op.append (r39op.append (r40op.append (r41op.append (r42op.append (r43op.append (r44op.append (r45op)))))))))
  have bit : ConditionHolds .HI u45.pstate = decide (z < i+4+d) := by
    change ConditionHolds .HI (AddWithCarry64 (reg u44 6) (~~~(reg u44 3)) true).2 = _
    rw [unsignedHi,(show reg u44 6 = BitVec.ofNat 64 (i+4+d) from word43),(show reg u44 3 = BitVec.ofNat 64 (z) from r3)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [value (by omega),value (by omega)]
  let t := {u45 with pc := (buffers a).entry + BitVec.ofNat 64 (if z < i+4+d then 464 else 184)}
  have eq : op540008e8 u45 = t := by
    unfold op540008e8 t
    rw [bit,p45.pc]
    by_cases b : z < i+4+d <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,?_⟩
  · simpa only [observe,events,List.cons_append,List.nil_append,adr38,adr41] using run
  by_cases b : z < i+4+d
  · rw [if_pos b]
    refine ⟨⟨?_,p45.live,by exact Framed.extend (t := t) p45.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,trivial⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4+d then 464 else 184) = _
    rw [if_pos b]
    rfl
  · rw [if_neg b]
    refine ⟨⟨?_,p45.live,by exact Framed.extend (t := t) p45.frame (MemoryFrame.refl _ _)⟩,⟨f.src,f.dst,f.mem,f.sp,f.vec,f.thread,f.fpsr,f.x18,f.x19,f.x20,f.x21,f.x22,f.x23,f.x24,f.x25,f.x26,f.x27,f.x28,f.x29,f.x30⟩,⟨r1,r3,r4,r8,word36,word43⟩⟩
    change (buffers a).entry + BitVec.ofNat 64 (if z < i+4+d then 464 else 184) = _
    rw [if_neg b]
    rfl

end Quic.OnCR.ARM64

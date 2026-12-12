import Proofs.QuicDerSigPutARM64Second

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address event readAt writeAt region contains_address address_add)

def finishTrace (b frame dst written : Address) : List Access :=
  [readAt b 60 (frame + 40) 8, readAt b 64 (frame + 48) 8, event b 68,
    readAt b 72 (frame + 24) 8, event b 76, writeAt b 80 dst 1, writeAt b 84 (dst+1) 1,
    event b 88, readAt b 92 (frame + 32) 8, writeAt b 96 written 8, event b 100,
    readAt b 104 frame 16, event b 108]

def finishState (s : State) : State :=
  scalar (scalar (scalar (scalar (scalar (scalar (scalar (scalar (scalar
    (scalar (scalar (scalar (scalar s 15) 16) 17) 18) 19) 20) 21) 22) 23) 24) 25) 26) 27

structure FinishInput (base integer : Address) (s : State) : Prop where
  pc : s.pc = address base 60
  live : s.status = .Running
  image : HasImage base s.mem
  aligned : s.spAligned = true
  stackWords : ∀ i < 8, s.mem.canRead (address s.sp (8*i)) 8 = true
  header0 : s.mem.canWrite (s.mem.read64 (s.sp + 24)) 1 = true
  header1 : s.mem.canWrite (s.mem.read64 (s.sp + 24) + 1) 1 = true
  countWritable : s.mem.canWrite (s.mem.read64 (s.sp + 32)) 8 = true
  stackOutside : ∀ i < 64, ¬ (region (s.mem.read64 (s.sp + 24)) 2).Contains (address s.sp i) ∧
    ¬ (region (s.mem.read64 (s.sp + 32)) 8).Contains (address s.sp i)
  codeOutside : ∀ i < imageARM64.length, ¬ (region (s.mem.read64 (s.sp + 24)) 2).Contains (address base i) ∧
    ¬ (region (s.mem.read64 (s.sp + 32)) 8).Contains (address base i)
  headerValid : (region (s.mem.read64 (s.sp + 24)) 2).Valid
  countValid : (region (s.mem.read64 (s.sp + 32)) 8).Valid

private theorem dstReload (s : State) :
    (scalar s 18).readReg64 .x1 = s.mem.read64 (s.sp + 24) := by
  simp [scalar, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem dstKept19 (s : State) :
    (scalar s 19).readReg64 .x1 = s.readReg64 .x1 := by
  simp [scalar, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem dstKept20 (s : State) :
    (scalar s 20).readReg64 .x1 = s.readReg64 .x1 := rfl

private theorem memKeep22 (s : State) : (scalar s 22).mem = s.mem := rfl

private theorem memKeep23 (s : State) : (scalar s 23).mem = s.mem := rfl

private theorem countReload (s : State) :
    (scalar s 23).readReg64 .x2 = s.mem.read64 (s.sp + 32) := by
  simp [scalar, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem countStore (s : State) :
    (scalar s 24).mem = s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x0) := rfl

private theorem lengthToCount (s : State) :
    (scalar (scalar s 22) 23).readReg64 .x0 = s.readReg64 .x0 + 2 := by
  simp [scalar, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem restoreThenReturn (s : State) :
    let t := scalar (scalar s 26) 27
    t.pc = s.mem.read64 (s.sp+8) ∧ t.sp = s.sp+64 ∧
    t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧
    t.readReg64 .lr = s.mem.read64 (s.sp+8) ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp [scalar, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write]

private theorem clearsStatus (s : State) : (scalar s 25).readReg64 .x0 = 0 := by
  simp [scalar, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

theorem finishSegment {b integer : Address} {s : State} (e : FinishInput b integer s) :
    let t := finishState s
    let size := s.mem.read64 (s.sp + 40) + s.mem.read64 (s.sp + 48)
    let dst := s.mem.read64 (s.sp + 24)
    let count := s.mem.read64 (s.sp + 32)
    Executes b integer (finishTrace b s.sp dst count) s t ∧
    t.status = .Running ∧ t.pc = s.mem.read64 (s.sp + 8) ∧
    t.sp = s.sp + 64 ∧ t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧
    t.readReg64 .lr = s.mem.read64 (s.sp + 8) ∧ t.readReg64 .x0 = 0 ∧
    t.mem = (((s.mem.write8 dst 0x30).write8 (dst+1) (size.setWidth 8)).write64 count (size + 2)) := by
  let n := s.mem.read64 (s.sp + 40) + s.mem.read64 (s.sp + 48)
  let dst := s.mem.read64 (s.sp + 24)
  let cnt := s.mem.read64 (s.sp + 32)
  let Allowed := fun a => (region dst 2).Contains a ∨ (region cnt 8).Contains a
  let s14 := s
  let s15 := scalar s14 15
  let s16 := scalar s15 16
  let s17 := scalar s16 17
  let s18 := scalar s17 18
  let s19 := scalar s18 19
  let s20 := scalar s19 20
  let s21 := scalar s20 21
  let s22 := scalar s21 22
  let s23 := scalar s22 23
  let s24 := scalar s23 24
  let s25 := scalar s24 25
  let s26 := scalar s25 26
  let s27 := scalar s26 27
  have advance (i : Nat) : address b (4*i) + 4#64 = address b (4*(i+1)) :=
    Quic.DerIntPut.ARM64.pcAdvance b i
  have pc14 : s14.pc = address b 60 := e.pc
  have pc15 : s15.pc = address b 64 := by
    change s14.pc + 4#64 = _
    rw [pc14]
    exact advance 15
  have pc16 : s16.pc = address b 68 := by
    change s15.pc + 4#64 = _
    rw [pc15]
    exact advance 16
  have pc17 : s17.pc = address b 72 := by
    change s16.pc + 4#64 = _
    rw [pc16]
    exact advance 17
  have pc18 : s18.pc = address b 76 := by
    change s17.pc + 4#64 = _
    rw [pc17]
    exact advance 18
  have pc19 : s19.pc = address b 80 := by
    change s18.pc + 4#64 = _
    rw [pc18]
    exact advance 19
  have pc20 : s20.pc = address b 84 := by
    change s19.pc + 4#64 = _
    rw [pc19]
    exact advance 20
  have pc21 : s21.pc = address b 88 := by
    change s20.pc + 4#64 = _
    rw [pc20]
    exact advance 21
  have pc22 : s22.pc = address b 92 := by
    change s21.pc + 4#64 = _
    rw [pc21]
    exact advance 22
  have pc23 : s23.pc = address b 96 := by
    change s22.pc + 4#64 = _
    rw [pc22]
    exact advance 23
  have pc24 : s24.pc = address b 100 := by
    change s23.pc + 4#64 = _
    rw [pc23]
    exact advance 24
  have pc25 : s25.pc = address b 104 := by
    change s24.pc + 4#64 = _
    rw [pc24]
    exact advance 25
  have pc26 : s26.pc = address b 108 := by
    change s25.pc + 4#64 = _
    rw [pc25]
    exact advance 26
  have addr20 : s19.readReg64 .x1 = dst := by
    calc
      s19.readReg64 .x1 = s18.readReg64 .x1 := dstKept19 s18
      _ = s17.mem.read64 (s17.sp + 24) := dstReload s17
      _ = dst := rfl
  have addr21 : s20.readReg64 .x1 = dst := (dstKept20 s19).trans addr20
  have m20 : s20.mem = s.mem.write8 dst 0x30 := by
    change s.mem.write8 (s19.readReg64 .x1) ((s19.readReg64 .x3).setWidth 8) = _
    rw [addr20]
    rfl
  have m21 : s21.mem = (s.mem.write8 dst 0x30).write8 (dst+1) (n.setWidth 8) := by
    change s20.mem.write8 (s20.readReg64 .x1 + 1) ((s20.readReg64 .x0).setWidth 8) = _
    rw [m20, addr21]
    rfl
  have readOutside (size off : Nat) (fit : off + size ≤ 64) (i : Nat) (ir : i < size) :
      ¬ Allowed (address (address s.sp off) i) := by
    rw [address_add]
    have h := e.stackOutside (off+i) (by omega)
    exact fun owns => owns.elim h.1 h.2
  have w20 : MemFrame Allowed s.mem s20.mem := by
    rw [m20]
    apply MemFrame.byte
    apply Or.inl
    have h := contains_address e.headerValid (show 0 < 2 by decide)
    rwa [Quic.DerIntPut.address_zero] at h
  have w21 : MemFrame Allowed s.mem s21.mem := by
    rw [m21]
    apply w20.trans (t := s20.mem)
    rw [m20]
    exact MemFrame.byte _ _ _ (Or.inl (contains_address e.headerValid (show 1 < 2 by decide)))
  have y : s21.mem.read64 (address s.sp 32) = cnt :=
    w21.readWord (address s.sp 32) (readOutside 8 32 (by decide))
  have addr24 : s23.readReg64 .x2 = cnt := by
    refine (countReload s22).trans ?_
    have mm : s22.mem = s21.mem := memKeep22 s21
    have pp : s22.sp = s.sp := rfl
    rw [mm, pp, show s.sp + 32 = address s.sp 32 from rfl]
    exact y
  have m24 : s24.mem = (s21.mem.write64 cnt (n + 2)) := by
    rw [show s24.mem = _ from countStore s23]
    rw [addr24]
    have size : s23.readReg64 .x0 = n + 2 := by
      rw [show s23.readReg64 .x0 = s21.readReg64 .x0 + 2 from lengthToCount s21]
      rfl
    rw [size]
    have mm : s23.mem = s21.mem := (memKeep23 s22).trans (memKeep22 s21)
    rw [mm]
  have w24 : MemFrame Allowed s.mem s24.mem := by
    rw [m24]
    exact w21.trans (MemFrame.word _ _ _ (fun i hi => Or.inr (contains_address e.countValid hi)))
  have codeOff (i : Nat) (hi : i < imageARM64.length) : ¬ Allowed (address b i) :=
    fun owns => owns.elim (e.codeOutside i hi).1 (e.codeOutside i hi).2
  have word (i : Nat) (hi : i < 8) : s.mem.canRead (address s.sp (8*i)) 8 = true :=
    e.stackWords i hi
  have word0 : s.mem.canRead s.sp 8 = true := by
    simpa only [Nat.mul_zero, Quic.DerIntPut.address_zero] using word 0 (by decide)
  have g15 : Grant s14 15 := And.intro e.aligned (word 5 (by decide))
  have g16 : Grant s15 16 := And.intro e.aligned (word 6 (by decide))
  have g18 : Grant s17 18 := And.intro e.aligned (word 3 (by decide))
  have g20 : Grant s19 20 := by
    change s.mem.canWrite (s19.readReg64 .x1) 1 = true
    rw [addr20]
    exact e.header0
  have g21 : Grant s20 21 := by
    change s20.mem.canWrite (s20.readReg64 .x1 + 1) 1 = true
    rw [addr21]
    simpa only [Memory.canWrite, Memory.allPerm, w20.perm] using e.header1
  have g23 : Grant s22 23 := by
    change s22.spAligned = true ∧ s22.mem.canRead (s22.sp + 32) 8 = true
    rw [memKeep22 s21, show s22.sp = s.sp from rfl]
    exact And.intro e.aligned (w21.readable (address s.sp 32) 8 (word 4 (by decide)))
  have g24 : Grant s23 24 := by
    change s23.mem.canWrite (s23.readReg64 .x2) 8 = true
    rw [addr24, memKeep23 s22, memKeep22 s21]
    simpa only [Memory.canWrite, Memory.allPerm, w21.perm] using e.countWritable
  have g26 : Grant s25 26 := by
    change s25.spAligned = true ∧ s25.mem.canRead s25.sp 8 = true ∧
      s25.mem.canRead (s25.sp+8) 8 = true
    rw [show s25.sp = s.sp from rfl]
    have mem25 (u : State) : (scalar u 25).mem = u.mem := rfl
    rw [mem25 s24]
    exact And.intro e.aligned (And.intro (w24.readable s.sp 8 word0)
      (w24.readable (address s.sp 8) 8 (word 1 (by decide))))
  have exe20 := w20.image e.image codeOff
  have exe21 := w21.image e.image codeOff
  have exe24 := w24.image e.image codeOff
  have image22 : HasImage b s22.mem := by rw [memKeep22 s21]; exact exe21
  have image23 : HasImage b s23.mem := by rw [memKeep23 s22]; exact image22
  have mem25 (u : State) : (scalar u 25).mem = u.mem := rfl
  have image25 : HasImage b s25.mem := by rw [mem25 s24]; exact exe24
  have mem26 (u : State) : (scalar u 26).mem = u.mem := rfl
  have image26 : HasImage b s26.mem := by rw [mem26 s25]; exact image25
  have e15 := executesStep b integer s14 ⟨15, by decide⟩ e.image e.live pc14 g15
  have e16 := executesStep b integer s15 ⟨16, by decide⟩ e.image e.live pc15 g16
  have e17 := executesStep b integer s16 ⟨17, by decide⟩ e.image e.live pc16 trivial
  have e18 := executesStep b integer s17 ⟨18, by decide⟩ e.image e.live pc17 g18
  have e19 := executesStep b integer s18 ⟨19, by decide⟩ e.image e.live pc18 trivial
  have e20 := executesStep b integer s19 ⟨20, by decide⟩ e.image e.live pc19 g20
  have e21 := executesStep b integer s20 ⟨21, by decide⟩ exe20 e.live pc20 g21
  have e22 := executesStep b integer s21 ⟨22, by decide⟩ exe21 e.live pc21 trivial
  have e23 := executesStep b integer s22 ⟨23, by decide⟩ image22 e.live pc22 g23
  have e24 := executesStep b integer s23 ⟨24, by decide⟩ image23 e.live pc23 g24
  have e25 := executesStep b integer s24 ⟨25, by decide⟩ exe24 e.live pc24 trivial
  have e26 := executesStep b integer s25 ⟨26, by decide⟩ image25 e.live pc25 g26
  have e27 := executesStep b integer s26 ⟨27, by decide⟩ image26 e.live pc26 trivial
  have obs15 : observe (instr ⟨15, by decide⟩) s14 = readAt b 60 (s.sp + 40) 8 := by
    change Access.mk s14.pc (some (s.sp + 40, 8)) none = _
    rw [pc14]
    rfl
  rw [obs15] at e15
  have obs16 : observe (instr ⟨16, by decide⟩) s15 = readAt b 64 (s.sp + 48) 8 := by
    change Access.mk s15.pc (some (s.sp + 48, 8)) none = _
    rw [pc15]
    rfl
  rw [obs16] at e16
  have obs17 : observe (instr ⟨17, by decide⟩) s16 = event b 68 := by
    change Access.mk s16.pc none none = _
    rw [pc16]
    rfl
  rw [obs17] at e17
  have obs18 : observe (instr ⟨18, by decide⟩) s17 = readAt b 72 (s.sp + 24) 8 := by
    change Access.mk s17.pc (some (s.sp + 24, 8)) none = _
    rw [pc17]
    rfl
  rw [obs18] at e18
  have obs19 : observe (instr ⟨19, by decide⟩) s18 = event b 76 := by
    change Access.mk s18.pc none none = _
    rw [pc18]
    rfl
  rw [obs19] at e19
  have obs20 : observe (instr ⟨20, by decide⟩) s19 = writeAt b 80 (dst) 1 := by
    change Access.mk s19.pc none (some (s19.readReg64 .x1 + 0#64, 1)) = _
    rw [addr20, BitVec.add_zero]
    rw [pc19]
    rfl
  rw [obs20] at e20
  have obs21 : observe (instr ⟨21, by decide⟩) s20 = writeAt b 84 (dst + 1) 1 := by
    change Access.mk s20.pc none (some (s20.readReg64 .x1 + 1, 1)) = _
    rw [addr21]
    rw [pc20]
    rfl
  rw [obs21] at e21
  have obs22 : observe (instr ⟨22, by decide⟩) s21 = event b 88 := by
    change Access.mk s21.pc none none = _
    rw [pc21]
    rfl
  rw [obs22] at e22
  have obs23 : observe (instr ⟨23, by decide⟩) s22 = readAt b 92 (s.sp + 32) 8 := by
    change Access.mk s22.pc (some (s.sp + 32, 8)) none = _
    rw [pc22]
    rfl
  rw [obs23] at e23
  have obs24 : observe (instr ⟨24, by decide⟩) s23 = writeAt b 96 (cnt) 8 := by
    change Access.mk s23.pc none (some (s23.readReg64 .x2 + 0#64, 8)) = _
    rw [addr24, BitVec.add_zero]
    rw [pc23]
    rfl
  rw [obs24] at e24
  have obs25 : observe (instr ⟨25, by decide⟩) s24 = event b 100 := by
    change Access.mk s24.pc none none = _
    rw [pc24]
    rfl
  rw [obs25] at e25
  have obs26 : observe (instr ⟨26, by decide⟩) s25 = readAt b 104 (s.sp) 16 := by
    change Access.mk s25.pc (some (s.sp, 16)) none = _
    rw [pc25]
    rfl
  rw [obs26] at e26
  have obs27 : observe (instr ⟨27, by decide⟩) s26 = event b 108 := by
    change Access.mk s26.pc none none = _
    rw [pc26]
    rfl
  rw [obs27] at e27
  have savedFp := w24.readWord (address s.sp 0) (readOutside 8 0 (by decide))
  rw [Quic.DerIntPut.address_zero] at savedFp
  have savedLr := w24.readWord (address s.sp 8) (readOutside 8 8 (by decide))
  obtain ⟨prePC, preSP, preFP, preLR, preX0, preMem, preLive⟩ := restoreThenReturn s25
  have mem25Eq := mem25 s24
  have hm : s27.mem = (s21.mem.write64 cnt (n+2)) :=
    preMem.trans (mem25Eq.trans m24)
  have outMem : s27.mem = (((s.mem.write8 dst 0x30).write8 (dst+1) (n.setWidth 8)).write64 cnt (n+2)) := by
    rw [hm, m21]
  have lrEq : s25.mem.read64 (s25.sp+8) = s.mem.read64 (s.sp+8) := by
    rw [mem25Eq, show s25.sp = s.sp from rfl]
    exact savedLr
  have fpEq : s25.mem.read64 s25.sp = s.mem.read64 s.sp := by
    rw [mem25Eq, show s25.sp = s.sp from rfl]
    exact savedFp
  have spEq : s25.sp = s.sp := rfl
  have endSP : s27.sp = s.sp + 64 := preSP.trans (congrArg (fun w : Address => w + 64) spEq)
  have observ : Executes b integer (finishTrace b s.sp dst cnt) s s27 := by
    exact append e15 (append e16 (append e17 (append e18 (append e19 (append e20 (append e21 (append e22 (append e23 (append e24 (append e25 (append e26 (e27))))))))))))
  exact ⟨observ, preLive.trans e.live, prePC.trans lrEq, endSP, preFP.trans fpEq,
    preLR.trans lrEq, preX0.trans (clearsStatus s24), outMem⟩

end Quic.DerSigPut.ARM64

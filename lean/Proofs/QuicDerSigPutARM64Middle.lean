import Proofs.QuicDerSigPutARM64First

set_option maxRecDepth 10000

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)
open Quic.DerIntPut (Access address address_add event readAt contains_address region slice)

def middleTrace (b frame : Address) : List Access :=
  [readAt b 28 (frame + 16) 8, event b 32, readAt b 36 (frame + 24) 8,
    readAt b 40 (frame + 40) 8, event b 44, event b 48, event b 52, event b 56]

def middleState (s : State) : State :=
  scalar (scalar (scalar (scalar (scalar (scalar (scalar (scalar s 7) 8) 9) 10) 11) 12) 13) 14

theorem middleSegment {b integer : Address} {s : State}
    (linked : integer = b - 128) (initialPC : s.pc = address b 28) (live : s.status = .Running)
    (image : HasImage b s.mem) (aligned : s.spAligned = true)
    (readSrc : s.mem.canRead (s.sp + 16) 8 = true)
    (readDst : s.mem.canRead (s.sp + 24) 8 = true)
    (readCount : s.mem.canRead (s.sp + 40) 8 = true) :
    let t := middleState s
    Executes b integer (middleTrace b s.sp) s t ∧
    t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = integer ∧
    t.readReg64 .lr = address b 60 ∧
    t.readReg64 .x0 = s.mem.read64 (s.sp + 16) + 32 ∧
    t.readReg64 .x1 = s.mem.read64 (s.sp + 24) + 2 + s.mem.read64 (s.sp + 40) ∧
    t.readReg64 .x2 = s.sp + 48 := by
  let s6 := s
  let s7 := scalar s6 7
  let s8 := scalar s7 8
  let s9 := scalar s8 9
  let s10 := scalar s9 10
  let s11 := scalar s10 11
  let s12 := scalar s11 12
  let s13 := scalar s12 13
  let s14 := scalar s13 14
  have advance (i : Nat) : address b (4*i) + 4#64 = address b (4*(i+1)) :=
    Quic.DerIntPut.ARM64.pcAdvance b i
  have pc6 : s6.pc = address b 28 := initialPC
  have pc7 : s7.pc = address b 32 := by
    change s6.pc + 4#64 = _
    rw [pc6]
    exact advance 7
  have pc8 : s8.pc = address b 36 := by
    change s7.pc + 4#64 = _
    rw [pc7]
    exact advance 8
  have pc9 : s9.pc = address b 40 := by
    change s8.pc + 4#64 = _
    rw [pc8]
    exact advance 9
  have pc10 : s10.pc = address b 44 := by
    change s9.pc + 4#64 = _
    rw [pc9]
    exact advance 10
  have pc11 : s11.pc = address b 48 := by
    change s10.pc + 4#64 = _
    rw [pc10]
    exact advance 11
  have pc12 : s12.pc = address b 52 := by
    change s11.pc + 4#64 = _
    rw [pc11]
    exact advance 12
  have pc13 : s13.pc = address b 56 := by
    change s12.pc + 4#64 = _
    rw [pc12]
    exact advance 13
  have pc14 : s14.pc = integer := by
    change s13.pc - 184 = integer
    rw [pc13, linked]
    unfold address
    bv_omega
  have lr14 : s14.readReg64 .lr = address b 60 := by
    change s13.pc + 4#64 = _
    rw [pc13]
    exact advance 14
  have grant7 : Grant s6 7 := And.intro aligned readSrc
  have e7 := executesStep b integer s6 ⟨7, by decide⟩ image live pc6 grant7
  have e8 := executesStep b integer s7 ⟨8, by decide⟩ image live pc7 trivial
  have grant9 : Grant s8 9 := And.intro aligned readDst
  have e9 := executesStep b integer s8 ⟨9, by decide⟩ image live pc8 grant9
  have grant10 : Grant s9 10 := And.intro aligned readCount
  have e10 := executesStep b integer s9 ⟨10, by decide⟩ image live pc9 grant10
  have e11 := executesStep b integer s10 ⟨11, by decide⟩ image live pc10 trivial
  have e12 := executesStep b integer s11 ⟨12, by decide⟩ image live pc11 trivial
  have e13 := executesStep b integer s12 ⟨13, by decide⟩ image live pc12 trivial
  have e14 := executesStep b integer s13 ⟨14, by decide⟩ image live pc13 trivial
  have obs7 : observe (instr ⟨7, by decide⟩) s6 = readAt b 28 (s.sp + 16) 8 := by
    change Access.mk s6.pc (some (s.sp + 16, 8)) none = _
    rw [pc6]
    rfl
  rw [obs7] at e7
  have obs8 : observe (instr ⟨8, by decide⟩) s7 = event b 32 := by
    change Access.mk s7.pc none none = _
    rw [pc7]
    rfl
  rw [obs8] at e8
  have obs9 : observe (instr ⟨9, by decide⟩) s8 = readAt b 36 (s.sp + 24) 8 := by
    change Access.mk s8.pc (some (s.sp + 24, 8)) none = _
    rw [pc8]
    rfl
  rw [obs9] at e9
  have obs10 : observe (instr ⟨10, by decide⟩) s9 = readAt b 40 (s.sp + 40) 8 := by
    change Access.mk s9.pc (some (s.sp + 40, 8)) none = _
    rw [pc9]
    rfl
  rw [obs10] at e10
  have obs11 : observe (instr ⟨11, by decide⟩) s10 = event b 44 := by
    change Access.mk s10.pc none none = _
    rw [pc10]
    rfl
  rw [obs11] at e11
  have obs12 : observe (instr ⟨12, by decide⟩) s11 = event b 48 := by
    change Access.mk s11.pc none none = _
    rw [pc11]
    rfl
  rw [obs12] at e12
  have obs13 : observe (instr ⟨13, by decide⟩) s12 = event b 52 := by
    change Access.mk s12.pc none none = _
    rw [pc12]
    rfl
  rw [obs13] at e13
  have obs14 : observe (instr ⟨14, by decide⟩) s13 = event b 56 := by
    change Access.mk s13.pc none none = _
    rw [pc13]
    rfl
  rw [obs14] at e14
  refine ⟨?_, live, rfl, rfl, pc14, lr14, ?_, ?_, ?_⟩
  · exact append e7 (append e8 (append e9 (append e10 (append e11 (append e12 (append e13 e14))))))
  all_goals
    simp [middleState, scalar, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write,
      BitVec.add_comm]

theorem firstSaved {os : OS} {l a : Load os.profile} {s u t : State}
    (entry : Loaded os l s) (first : FirstCall os l a s u t) :
    let p := key (os := os) l s
    SavedStack (p.stackBase os.profile) p.src p.dst p.written s t.mem := by
  dsimp only
  let p := key (os := os) l s
  let frame := p.stackBase os.profile
  let q := integerKey os.profile p false 28
  have valid : (region frame 64).Valid := by cases os <;> exact entry.geometry.stackValid
  have dstBound : p.r.bytes ≤ 35 :=
    (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  obtain ⟨_, dstInside⟩ := integerDestinationFits entry.geometry dstBound false 28
  have countEq : q.written = address frame 40 := by cases os <;> rfl
  have readWord (i : Nat) (bound : i + 8 ≤ 40) :
      t.mem.read64 (address frame i) = u.mem.read64 (address frame i) := by
    apply first.calleeMem.readWord
    intro j hj h
    rw [address_add] at h
    have ij : i + j < 64 := by omega
    rcases h with h | h
    · have inStack : (p.stack os.profile).Contains (address frame (i+j)) := by
        cases os <;> exact contains_address valid ij
      exact entry.geometry.outputDisjoint.2.1 _ (dstInside _ h) inStack
    · have nat := Quic.DerIntPut.address_nat valid ij
      have pos := Quic.DerIntPut.address_nat valid (show 40 < 64 by decide)
      change (region q.written 8).Contains (address frame (i+j)) at h
      rw [countEq] at h
      change (address frame 40).toNat ≤ (address frame (i+j)).toNat ∧ _ at h
      rw [pos, nat] at h
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq := readWord 0 (by decide)
    rw [Quic.DerIntPut.address_zero] at eq
    exact eq.trans first.prologueStack.fp
  · exact (readWord 8 (by decide)).trans first.prologueStack.lr
  · exact (readWord 16 (by decide)).trans first.prologueStack.source
  · exact (readWord 24 (by decide)).trans first.prologueStack.destination
  · exact (readWord 32 (by decide)).trans first.prologueStack.count

theorem firstCount {os : OS} {l a : Load os.profile} {s u t : State}
    (entry : Loaded os l s) (first : FirstCall os l a s u t) :
    let p := key (os := os) l s
    t.mem.read64 (address (p.stackBase os.profile) 40) = BitVec.ofNat 64 p.r.bytes := by
  dsimp only
  let p := key (os := os) l s
  let q := integerKey os.profile p false 28
  have run := first.calleeRun
  rw [← first.sameKey] at run
  have result := (Quic.DerIntPut.ARM64.output os a u t _ first.loaded run).2.1
  have sizeEq := (scalar_size (Quic.DerIntPut.length_slice s.mem.read8 p.src 32)).1
  have sameSource : slice u.mem.read8 q.src 32 = slice s.mem.read8 p.src 32 := by
    have inputEq : q.src = p.src := by
      change address p.src 0 = p.src
      apply Quic.DerIntPut.address_zero
    rw [inputEq]
    apply Quic.DerIntPut.slice_ext
    intro i hi
    apply first.prologueMem.outside
    intro owns
    have src : p.source.Contains (address p.src i) :=
      contains_address entry.geometry.valuesValid.1 (by omega)
    exact (geometryValueSources entry.geometry).2.2 _ (stackWritableInside owns) src
  change t.mem.read64 (Quic.DerIntPut.ARM64.key (os := os) a u).written =
    BitVec.ofNat 64 (Quic.DerIntPut.reference
      (slice u.mem.read8 (Quic.DerIntPut.ARM64.key (os := os) a u).src 32)).length at result
  rw [first.sameKey, sameSource, sizeEq] at result
  cases os <;> exact result

end Quic.DerSigPut.ARM64

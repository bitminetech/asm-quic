import Proofs.QuicConnFindODCIDARM64Tests

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base target : Word} {m : Memory} {s : State} {b : Buffers} {i n : Nat}

variable {u : State}


structure Publish (base target : Word) (u : State) (b : Buffers) (v : Word) (s : State) : Prop
    extends Preserves u b s where
  ready : Ready base target 60 s
  value : s.readReg64 (g 12) = v

def Cursor (base target : Word) (u : State) (b : Buffers) (i n : Nat) (s : State) :=
  Ready base target 10 s ∧ Invariant u b i n s

theorem Preserves.pc (h : Preserves u b s) (pc : Word) : Preserves u b (s.setPC pc) :=
  ⟨h.mem,h.stack,h.ambientEq,h.link,h.out,h.preserved⟩

theorem Preserves.write11 (h : Preserves u b s) (v : Word) :
    Preserves u b (rwrite s 11 v) := by
  refine ⟨h.mem,h.stack,h.ambientEq,?_,?_,?_⟩
  · simpa [rwrite,g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write] using h.link
  · simpa [rwrite,g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write] using h.out
  · intro j high
    have away : j ≠ 11#5 := by intro eq; subst j; revert high; decide
    simpa [rwrite,State.advancePC,State.writeReg64,State.writeReg,g,RegFile.read,RegFile.write,away]
      using h.preserved j high

theorem Preserves.write12 (h : Preserves u b s) (v : Word) :
    Preserves u b (rwrite s 12 v) := by
  refine ⟨h.mem,h.stack,h.ambientEq,?_,?_,?_⟩
  · simpa [rwrite,g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write] using h.link
  · simpa [rwrite,g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,RegFile.read,RegFile.write] using h.out
  · intro j high
    have away : j ≠ 12#5 := by intro eq; subst j; revert high; decide
    simpa [rwrite,State.advancePC,State.writeReg64,State.writeReg,g,RegFile.read,RegFile.write,away]
      using h.preserved j high


theorem miss (h : Ready base target 59 s) (f : Preserves u b s) :
    ∃ t, Prefix (program base) target s (eventsAt base [59] []) t ∧
      Publish base target u b 0 t := by
  obtain ⟨run,ready⟩ := stepMove ⟨59,by decide⟩ 12 0 h rfl
  refine ⟨_,run,f.write12 _,ready,?_⟩
  simp [rwrite,g,State.readReg64,State.readReg,State.advancePC,State.writeReg64,State.writeReg,
    RegFile.read,RegFile.write]

theorem foundSlot (h : Ready base target 52 s) (f : Invariant u b i n s) :
    ∃ t, Prefix (program base) target s (eventsAt base [52,53] []) t ∧
      Publish base target u b (BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i)) t := by
  obtain ⟨first,ready⟩ := stepSubReg ⟨52,by decide⟩ 12 12 3 h rfl
  obtain ⟨second,last⟩ := stepJump ⟨53,by decide⟩ 60 28 ready rfl rfl
  refine ⟨_,first.append second,(f.toPreserves.write12 _).pc _,last,?_⟩
  change s.readReg64 (g 12) - s.readReg64 (g 3) = _
  rw [f.slot,f.node,offsetFromBase]

theorem bump (h : Ready base target 54 s) (f : Invariant u b i (n+1) s) :
    ∃ t, Prefix (program base) target s (eventsAt base [54,55,56] []) t ∧
      Cursor base target u b (i+1) n t := by
  let a := rwrite s 12 (s.readReg64 (g 12) + 2520)
  let d := rwrite a 11 (a.readReg64 (g 11) - 1)
  have step1 : (program base).evalInst (atSite ⟨54,by decide⟩) s = a :=
    addImm _ _ 12 12 2520
  obtain ⟨t54,h55⟩ := linear ⟨54,by decide⟩ h step1 rfl rfl rfl
  have step2 : (program base).evalInst (atSite ⟨55,by decide⟩) a = d :=
    subImm _ _ 11 11 1
  obtain ⟨t55,h56⟩ := linear ⟨55,by decide⟩ h55 step2 rfl rfl rfl
  obtain ⟨t56,last⟩ := stepJump ⟨56,by decide⟩ 10 (-184) h56 rfl (by decide +kernel)
  have hold : Preserves u b d := (f.toPreserves.write12 _).write11 _
  refine ⟨_,t54.append (t55.append t56),last,(Invariant.setPC (s := d) ?_ _)⟩
  refine ⟨hold,f.cid,f.sock,f.address,f.node,f.size,?_,?_⟩
  · change s.readReg64 (g 11) - 1 = _
    rw [f.count,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · change s.readReg64 (g 12) + 2520 = _
    rw [f.slot,nextSlot]

theorem exitEmpty (os : OS) (ok : Cursor base target u b i 0 s) :
    ∃ t, Prefix (program base) target s (emptyTrace os.profile base) t ∧ Publish base target u b 0 t := by
  obtain ⟨h,f⟩ := ok
  have zero : s.readReg .W64 (g 11) = 0 := f.count
  have enter := stepCBZ ⟨10,by decide⟩ 59 .W64 11 196 h rfl rfl
  dsimp only at enter
  rw [if_pos zero] at enter
  obtain ⟨t10,r⟩ := enter
  obtain ⟨t,run,pub⟩ := miss r (f.toPreserves.pc _)
  refine ⟨t,?_,pub⟩
  cases os <;> exact t10.append run

theorem enterLoop (ok : Cursor base target u b i (n+1) s) (bound : n+1 < 65536) :
    ∃ t, Prefix (program base) target s (eventsAt base [10] []) t ∧ Ready base target 11 t ∧
      Invariant u b i (n+1) t := by
  obtain ⟨h,f⟩ := ok
  have nz : s.readReg .W64 (g 11) ≠ 0 := by
    change s.readReg64 (g 11) ≠ 0
    rw [f.count]
    intro eq
    have hv := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at hv
    change (n+1) % 2^64 = 0 at hv
    omega
  have enter := stepCBZ ⟨10,by decide⟩ 59 .W64 11 196 h rfl rfl
  dsimp only at enter
  rw [if_neg nz] at enter
  exact ⟨_,enter.1,enter.2,f.setPC _⟩

end Quic.ConnFindODCID.ARM64

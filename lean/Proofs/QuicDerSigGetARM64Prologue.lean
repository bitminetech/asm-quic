import Proofs.QuicDerSigGetARM64Memory

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add)
open Quic.DerIntGet.ARM64 (ByteFrame cc64 r64)
open Quic.Put24.Contract (Load)

def savedFrame (s : State) : Memory :=
  let f := s.sp - 80
  (s.mem.write64 (address f 0) (r64 s (.gpr 29))).write64 (address f 8) (r64 s .lr)

def stackTrace (p : Public) : List Access :=
  [⟨p.entry, none, some (p.sp - 80, 16)⟩, ⟨address p.entry 4, none, none⟩]

structure FrameReady (s t : State) : Prop where
  sp : t.sp = s.sp - 80
  mem : t.mem = savedFrame s
  live : t.status = s.status
  unchanged : ∀ i : BitVec 5, i ≠ 29 → t.regs.read i = s.regs.read i

theorem savePrologue {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    let p := key (os := os) l g.state
    ∃ t, Executes l.actualEntry (integerActual l) (stackTrace p) g.state t ∧
      FrameReady g.state t ∧ t.pc = address p.entry 8 ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.mem := by
  let p := key (os := os) l g.state
  let s := g.state
  let b := l.actualEntry
  let f := s.sp - 80
  let s0 := scalar b s 0
  let s1 := scalar b s0 1
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have gStack : (p.stack os.profile).Valid := h.geometry.valid _ (by simp [p])
  have valid : p.stackWritable.Valid := by
    simpa [Public.stack, Public.stackWritable, stackSize] using gStack
  have wr0 := (h.stackWord 0 (by decide)).2
  have wr1 := (h.stackWord 1 (by decide)).2
  have grant : allowed s 0 := ⟨spAlignedOf s h.stackAligned, wr0, wr1⟩
  have m0 : ByteFrame p.stackWritable.Contains s.mem s0.mem := by
    have written : s0.mem = savedFrame s := rfl
    rw [written]
    have a := stackWrite valid (offset := 0) (by decide) s.mem (r64 s (.gpr 29))
    have c := stackWrite valid (offset := 8) (by decide) (s.mem.write64 (address f 0) (r64 s (.gpr 29))) (r64 s .lr)
    exact ByteFrame.trans (allowed := p.stackWritable.Contains) a c
  have stable : ByteFrame (LocalWrites p g.extents) g.state.mem s0.mem :=
    m0.mono (fun _ h => Or.inl h)
  have img := wrapperImageOfFrame h stable
  have first := step (integer := integerActual l) h.image ⟨0, by decide⟩ (by change s.pc = address b 0; rw [Quic.DerIntGet.address_zero]; exact h.pc) grant h.live
  have second := step (integer := integerActual l) img ⟨1, by decide⟩
    (show s0.pc = address b 4 by rfl) trivial (show s0.status = .Running from h.live)
  have hpc := h.pc
  have trace : [(observe (instructions[0]'(by decide)) s),
      (observe (instructions[1]'(by decide)) s0)] = stackTrace p := by
    simp only [stackTrace, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64]
    change s.pc = b at hpc
    rw [hpc]
    change [Access.mk b none (some (s.sp + (-80#64), 16)), Access.mk (address b 4) none none] =
      [Access.mk b none (some (s.sp - 80, 16)), Access.mk (address b 4) none none]
    rw [BitVec.sub_eq_add_neg]
    rfl
  have run := append first second
  change Executes b (integerActual l) [observe (instructions[0]'(by decide)) s,
    observe (instructions[1]'(by decide)) s0] s s1 at run
  rw [trace] at run
  have mem1 : s1.mem = savedFrame s := rfl
  refine ⟨s1, run, ⟨rfl, mem1, rfl, ?_⟩, rfl, m0⟩
  intro i apart
  have different : i ≠ 29#5 := apart
  simp [s1, s0, scalar, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, different, s]

def capacityTrace (p : Public) : List Access :=
  [⟨address p.entry 8, some (address p.bounds 8, 8), none⟩,
    ⟨address p.entry 12, none, none⟩, ⟨address p.entry 16, none, none⟩] ++
  if p.foundCapacity < 8 then [] else
    [⟨address p.entry 20, some (address p.bounds 16, 8), none⟩,
      ⟨address p.entry 24, none, none⟩, ⟨address p.entry 28, none, none⟩]

def capacitySite (p : Public) : Nat :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64 then 45 else 8

end Quic.DerSigGet.ARM64

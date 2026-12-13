import Proofs.QuicDerSigGetARM64Prologue

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add region)
open Quic.DerIntGet.ARM64 (ByteFrame r64)
open Quic.Put24.Contract (Load)

def savedArgs (s : State) : Memory :=
  let f := s.sp - 80
  (((savedFrame s).write64 (address f 56) (r64 s .x0)).write64
    (address f 64) (r64 s .x2)).write64 (address f 72) (r64 s .x3)

def argTrace (p : Public) : List Access :=
  let f := p.sp - 80
  [⟨address p.entry 32, none, some (address f 56, 16)⟩,
   ⟨address p.entry 36, none, some (address f 72, 8)⟩]

structure ArgsSaved (s t : State) : Prop where
  sp : t.sp = s.sp - 80
  mem : t.mem = savedArgs s
  live : t.status = .Running
  unchanged : ∀ i : BitVec 5, i ≠ 29 → i ≠ 9 → t.regs.read i = s.regs.read i

theorem saveArgs {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (ready : CapacityReady g.state s) (pc : s.pc = address l.actualEntry 32)
    (prefixFrame : ByteFrame (key (os := os) l g.state).stackWritable.Contains g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (argTrace p) s t ∧
      ArgsSaved g.state t ∧ t.pc = address p.entry 40 ∧
      ByteFrame p.stackWritable.Contains g.state.mem t.mem := by
  let p := key (os := os) l g.state
  let b := l.actualEntry
  let start := g.state
  let f := p.sp - 80
  let a := scalar b s 8
  let t := scalar b a 9
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have gStack : (p.stack os.profile).Valid := h.geometry.valid _ (by simp [p])
  have valid : p.stackWritable.Valid := by
    simpa [Public.stack, Public.stackWritable, stackSize] using gStack
  have same0 : r64 s .x0 = p.input := by
    exact ready.unchanged 0 (by decide) (by decide)
  have same2 : r64 s .x2 = p.found := by
    exact ready.unchanged 2 (by decide) (by decide)
  have same3 : r64 s .x3 = p.signature := by
    exact ready.unchanged 3 (by decide) (by decide)
  have half : a.mem = (s.mem.write64 (address f 56) p.input).write64 (address f 64) p.found := by
    change (s.mem.write64 (address s.sp 56) (r64 s .x0)).write64
      (address s.sp 64) (r64 s .x2) = _
    rw [same0, same2, ready.sp]
    rfl
  have whole : t.mem = a.mem.write64 (address f 72) p.signature := by
    change a.mem.write64 (address s.sp 72) (r64 s .x3) = _
    rw [same3, ready.sp]
    rfl
  have fr56 := stackWrite valid (offset := 56) (by decide) s.mem p.input
  have fr64 := stackWrite valid (offset := 64) (by decide) (s.mem.write64 (address f 56) p.input) p.found
  have frA : ByteFrame p.stackWritable.Contains start.mem a.mem :=
    prefixFrame.trans (half.symm ▸ fr56.trans fr64)
  have frT : ByteFrame p.stackWritable.Contains start.mem t.mem :=
    frA.trans (whole.symm ▸ stackWrite valid (offset := 72) (by decide) a.mem p.signature)
  have imageS := wrapperImageOfFrame h (prefixFrame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have imageA := wrapperImageOfFrame h (frA.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have aligned : s.spAligned = true := by
    apply spAlignedOf
    rw [ready.sp]
    exact frameBaseAligned h.stackAligned
  have write56 : s.mem.canWrite (address s.sp 56) 8 = true := by
    rw [ready.sp, prefixFrame.canWrite]
    exact (h.stackWord 7 (by decide)).2
  have write64 : s.mem.canWrite (address s.sp 64) 8 = true := by
    rw [ready.sp, prefixFrame.canWrite]
    exact (h.stackWord 8 (by decide)).2
  have write72 : a.mem.canWrite (address s.sp 72) 8 = true := by
    rw [ready.sp, frA.canWrite]
    exact (h.stackWord 9 (by decide)).2
  have one := step (integer := integerActual l) imageS ⟨8, by decide⟩ pc
    (show allowed s 8 from ⟨aligned, write56, write64⟩) ready.live
  have two := step (integer := integerActual l) (s := a) imageA ⟨9, by decide⟩ (by rfl)
    (show allowed a 9 from ⟨aligned, write72⟩) ready.live
  have run := appendStable one two
  change StableExecutes b (integerActual l)
    [observe (instructions[8]'(by decide)) s, observe (instructions[9]'(by decide)) a] s t at run
  have trace : [observe (instructions[8]'(by decide)) s, observe (instructions[9]'(by decide)) a] =
      argTrace p := by
    simp only [argTrace, instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, pc]
    change [Access.mk (address b 32) none (some (address s.sp 56, 16)),
      Access.mk (address b 36) none (some (address s.sp 72, 8))] = _
    rw [ready.sp]
    rfl
  rw [trace] at run
  refine ⟨t, run, ⟨ready.sp, ?_, ready.live, ready.unchanged⟩, rfl, frT⟩
  rw [whole, half, ready.mem]
  rfl

end Quic.DerSigGet.ARM64

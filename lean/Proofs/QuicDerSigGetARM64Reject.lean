import Proofs.QuicDerSigGetARM64Return

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero region)
open Quic.DerIntGet.ARM64 (ByteFrame r64 readWordWrite)
open Quic.Put24.Contract (Load)

theorem savedWordAt {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (i : Nat) (fits : i + 8 ≤ 56) :
    let f := g.state.sp - 80
    (savedArgs g.state).read64 (address f i) = (savedFrame g.state).read64 (address f i) := by
  let p := key (os := os) l g.state
  let f := g.state.sp - 80
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have valid : (region f 80).Valid := by
    simpa [f, Public.stack, size] using h.geometry.valid (p.stack os.profile) (by simp [p])
  change ((((savedFrame g.state).write64 (address f 56) (r64 g.state .x0)).write64
    (address f 64) (r64 g.state .x2)).write64 (address f 72) (r64 g.state .x3)).read64
      (address f i) = _
  rw [frameWordOther f _ _ 72 i (Or.inr (by omega)) (by decide) (by omega) valid,
    frameWordOther f _ _ 64 i (Or.inr (by omega)) (by decide) (by omega) valid,
    frameWordOther f _ _ 56 i (Or.inr (by omega)) (by decide) (by omega) valid]

theorem headerRestore {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (ready : HeaderReady g.state s (key (os := os) l g.state)) :
    let p := key (os := os) l g.state
    RestoreReady g.state s ∧
      s.mem.read64 (address s.sp 64) = p.found ∧ s.mem.canRead (address s.sp 64) 8 = true := by
  let f := g.state.sp - 80
  let p := key (os := os) l g.state
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have valid : (region f 80).Valid := by
    simpa [f, Public.stack, size] using h.geometry.valid (p.stack os.profile) (by simp [p])
  have grant (j : Nat) (hj : j < 10) : s.mem.canRead (address s.sp (8*j)) 8 = true := by
    rw [ready.sp, ready.mem]
    exact savedArgsReadable _ (h.stackWord j hj).1
  refine ⟨⟨ready.sp, ?_, ?_, ?_, grant 1 (by decide), ready.live⟩, ?_, grant 8 (by decide)⟩
  · rw [ready.sp, ready.mem]
    change (savedArgs g.state).read64 f = _
    rw [← address_zero f, savedWordAt h 0 (by decide)]
    change ((g.state.mem.write64 (address f 0) (r64 g.state (.gpr 29))).write64
      (address f 8) (r64 g.state .lr)).read64 (address f 0) = _
    rw [frameWordOther f _ _ 8 0 (by decide) (by decide) (by decide) valid, readWordWrite]
  · rw [ready.sp, ready.mem, savedWordAt h 8 (by decide)]
    exact readWordWrite _ _ _
  · simpa only [Nat.mul_zero, address_zero] using grant 0 (by decide)
  · rw [ready.sp, ready.mem]
    change ((((savedFrame g.state).write64 (address f 56) p.input).write64
      (address f 64) p.found).write64 (address f 72) p.signature).read64 (address f 64) = p.found
    rw [frameWordOther f _ _ 72 64 (by decide) (by decide) (by decide) valid, readWordWrite]

def rejectHeaderTrace (p : Public) : List Access :=
  headerTrace p ++ [⟨address p.entry 188, none, none⟩] ++ publicationTrace p ++ returnTrace p

theorem rejectHeader {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (found : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (scalar : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (invalid : let p := key (os := os) l g.state
      (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p) :
    let p := key (os := os) l g.state
    ∃ t, Executes l.actualEntry (integerActual l) (rejectHeaderTrace p) g.state t ∧
      t.pc = p.continuation ∧ t.sp = p.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 0 ∧ t.mem.read64 p.found = 0 ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = g.state.regs.read i) ∧
      ByteFrame (fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a)
        g.state.mem t.mem := by
  let p := key (os := os) l g.state
  obtain ⟨s, headRun, ready, writable, route⟩ := validCapacityHeader h found scalar
  have pc : s.pc = address p.entry 188 := by
    change (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p at invalid
    change s.pc = address p.entry
      (if p.count < 8 ∨ 72 < p.count then 188 else if sequencePassed p then 88 else 188) at route
    by_cases bad : p.count < 8 ∨ 72 < p.count
    · simpa only [if_pos bad] using route
    · have badSeq := invalid.resolve_left bad
      simpa only [if_neg bad, if_neg badSeq] using route
  have scope := writable.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl)
  obtain ⟨a, markerRun, marked, markedPC⟩ := rejectMarker (integer := integerActual l)
    (wrapperImageOfFrame h scope) ready.live pc
  obtain ⟨restored, pointer, read⟩ := headerRestore h ready
  have restore : RestoreReady g.state a :=
    ⟨marked.sp.trans restored.sp, by rw [marked.mem, marked.sp]; exact restored.fp,
      by rw [marked.mem, marked.sp]; exact restored.lr,
      by rw [marked.mem, marked.sp]; exact restored.read0,
      by rw [marked.mem, marked.sp]; exact restored.read8,
      marked.live.trans restored.live⟩
  obtain ⟨b, publish, atRestore, restoreB, status, mem, imageB, nonvolatile⟩ :=
    publishFound h markedPC restore (by rw [marked.mem, marked.sp]; exact pointer)
      (by rw [marked.mem, marked.sp]; exact read) found (marked.mem.symm ▸ scope)
  obtain ⟨t, tail, pcT, sp, sameMem, live, fp, lr, other⟩ := restoreReturn h atRestore restoreB imageB
  have exactFrame : ByteFrame (fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a)
      g.state.mem t.mem := by
    rw [sameMem, mem, marked.mem]
    apply (writable.mono (Q := fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a)
      (fun _ => Or.inl)).trans
    apply ByteFrame.word
    intro i hi
    have bound := Nat.le_trans found h.geometry.declared.2.1
    have valid : (region p.found g.extents.found).Valid := h.geometry.valid _ (by simp [p])
    exact Or.inr (Quic.DerIntGet.contains_of_index _ (Quic.DerIntGet.valid_mono bound valid) hi)
  refine ⟨t, append (append (append headRun markerRun) publish) tail, pcT, sp, live, ?_, ?_, ?_, exactFrame⟩
  · change t.regs.read 0 = 0
    rw [other 0 (by decide) (by decide)]
    exact status
  · rw [sameMem, mem, readWordWrite]
    exact marked.word
  · intro i n
    by_cases fpReg : i = 29
    · exact fpReg ▸ fp
    by_cases lrReg : i = 30
    · exact lrReg ▸ lr
    have n9 : i ≠ 9 := by intro eq; subst i; contradiction
    have n10 : i ≠ 10 := by intro eq; subst i; contradiction
    have n11 : i ≠ 11 := by intro eq; subst i; contradiction
    exact (other i fpReg lrReg).trans ((nonvolatile i n).trans
      ((marked.unchanged i n9 n10).trans (ready.unchanged i fpReg n9 n10 n11)))

end Quic.DerSigGet.ARM64

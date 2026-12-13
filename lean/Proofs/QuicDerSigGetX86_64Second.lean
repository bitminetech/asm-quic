import Proofs.QuicDerSigGetX86_64Results
import Proofs.QuicDerSigGetX86_64Setup

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero)
open Quic.DerIntGet.X86_64 (ByteFrame atPC write logical store reg arithmetic
  logicZero readWordWrite branch)
open Quic.Put24.Contract (Load)

def nextGateTrace (p : Public) : List Access :=
  [⟨address p.entry 126, some (address (frameAddress p) 32, 8), none⟩,
   ⟨address p.entry 131, none, none⟩, ⟨address p.entry 134, none, none⟩]

theorem nextGate {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : Cpu} (pc : s.rip = address l.actualEntry 126) (live : s.ms = none)
    (rsp : s.regs.rsp = frameAddress (key (os := os) l g.cpu))
    (scope : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    let next := s.mem.readSize .q (address (frameAddress p) 32)
    ∃ t, Executes l.actualEntry (integerActual l) (nextGateTrace p) s t ∧
      t.rip = address p.entry (if next.toNat = 0 then 193 else 136) ∧
      t.regs.rax = next ∧ t.mem = s.mem ∧ t.regs.rsp = frameAddress p ∧
      t.ms = none ∧ Frame s t := by
  let b := l.actualEntry
  let p := key (os := os) l g.cpu
  let next := s.mem.readSize .q (address (frameAddress p) 32)
  let a := scalar b s 26
  let c := scalar b a 27
  let t := scalar b c 28
  have nextRead : a.regs.rax = next := by
    change s.mem.readSize .q (s.regs.rsp + 32) = _
    rw [rsp]
    rfl
  have condition : Cc.e.eval c.flags = decide (next.toNat = 0) := by
    change Cc.e.eval (Flags.logic .q a.regs.rax _ _) = _
    rw [logicZero, nextRead]
  have destination : t = atPC b (if next.toNat = 0 then 193 else 136) c := by
    unfold t scalar branch
    rw [condition]
    by_cases zero : next.toNat = 0 <;> simp [zero]
  have img := wrapperImageOfFrame h scope
  have ready : BlockReady b [26,27,28] s :=
    ⟨by decide, pc, img, by intro impossible; contradiction,
      by decide, rfl, img, by intro impossible; contradiction,
      by decide, rfl, img, by intro impossible; contradiction, trivial⟩
  have code := codeCanonical h
  obtain ⟨run, frame, remains⟩ := blockExec (integer := integerActual l) ready live code.1 code.2
  have trace : blockTrace b [26,27,28] s = nextGateTrace p := by
    change [Access.mk s.rip (some (({base := some .rsp, disp := 32} : Ea).addr s _, 8)) none,
      ⟨address b 131, none, none⟩, ⟨address b 134, none, none⟩] = _
    simp [nextGateTrace, pc, Ea.addr, Ea.offset, Regs.get, Scale.toVal, rsp, address, b, p, key]
  rw [trace] at run
  refine ⟨t, run, ?_, ?_, ?_, ?_, remains, frame⟩ <;> rw [destination]
  · rfl
  · exact nextRead
  · rfl
  · exact rsp

def secondSetupTrace (p : Public) : List Access :=
  let f := frameAddress p
  [⟨address p.entry 136, none, some (address f 8, 8)⟩,
   ⟨address p.entry 141, some (address f 40, 8), none⟩,
   ⟨address p.entry 146, none, none⟩, ⟨address p.entry 149, none, none⟩,
   ⟨address p.entry 154, some (address f 56, 8), none⟩, ⟨address p.entry 159, none, none⟩]

theorem prepareSecond {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : Cpu} (pc : s.rip = address l.actualEntry 136) (live : s.ms = none)
    (rsp : s.regs.rsp = frameAddress (key (os := os) l g.cpu))
    (saved : SavedWords (key (os := os) l g.cpu) s)
    (count : (s.mem.readSize .q (frameAddress (key (os := os) l g.cpu))).toNat = (key (os := os) l g.cpu).count)
    (nextCapacity : let p := key (os := os) l g.cpu
      (s.mem.readSize .q (address (frameAddress p) 16)).toNat = 8)
    (magnitudeCapacity : let p := key (os := os) l g.cpu
      (s.mem.readSize .q (address (frameAddress p) 24)).toNat = 32)
    (scope : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (secondSetupTrace p) s t ∧
      t.rip = address p.entry 163 ∧ t.regs.rsp = frameAddress p ∧ t.ms = none ∧ Frame s t ∧
      Prepared p {t with regs := t.regs.set .rsp (t.regs.rsp - 8)} s.regs.rax.toNat 32 ∧
      SavedWords p t ∧ ByteFrame p.stackWritable.Contains s.mem t.mem ∧
      ByteFrame (LocalWrites p g.extents) g.cpu.mem t.mem := by
  let b := l.actualEntry
  let p := key (os := os) l g.cpu
  let f := frameAddress p
  let a := scalar b s 29
  let c := scalar b a 30
  let d := scalar b c 31
  let e := scalar b d 32
  let u := scalar b e 33
  let t := scalar b u 34
  let m := s.mem.writeSize .q (address f 8) s.regs.rax
  have mem : a.mem = m := by
    change s.mem.writeSize .q (s.regs.rsp + 8) (s.regs.rax &&& BitVec.allOnes 64) = m
    rw [rsp, BitVec.and_allOnes]
    rfl
  have localFrame := stackWrite h.geometry (i := 8) (by decide) s.mem s.regs.rax
  have frame := scope.trans (localFrame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have img := wrapperImageOfFrame h scope
  have afterImg : HasImage b a.mem := by
    rw [mem]
    exact wrapperImageOfFrame h frame
  have ready : BlockReady b [29,30,31,32,33,34] s :=
    ⟨by decide, pc, img, by intro impossible; contradiction,
      by decide, rfl, afterImg, by intro impossible; contradiction,
      by decide, rfl, afterImg, by intro impossible; contradiction,
      by decide, rfl, afterImg, by intro impossible; contradiction,
      by decide, rfl, afterImg, by intro impossible; contradiction,
      by decide, rfl, afterImg, by intro impossible; contradiction, trivial⟩
  have code := codeCanonical h
  obtain ⟨run, abi, remains⟩ := blockExec (integer := integerActual l) ready live code.1 code.2
  have trace : blockTrace b [29,30,31,32,33,34] s = secondSetupTrace p := by
    change [Access.mk s.rip none (some (({base := some .rsp, disp := 8} : Ea).addr s _, 8)),
      ⟨address b 141, some (({base := some .rsp, disp := 40} : Ea).addr a _, 8), none⟩,
      ⟨address b 146, none, none⟩, ⟨address b 149, none, none⟩,
      ⟨address b 154, some (({base := some .rsp, disp := 56} : Ea).addr e _, 8), none⟩,
      ⟨address b 159, none, none⟩] = _
    simp [secondSetupTrace, a, c, d, e, scalar, atPC, store, write, pc, Ea.addr, Ea.offset, Regs.get,
      Regs.set, Scale.toVal, rsp, address, f, b, p, key]
  rw [trace] at run
  have same (i : Nat) (apart : i+8 ≤ 8 ∨ 16 ≤ i) (hi : i ≤ 72) :
      t.mem.readSize .q (address f i) = s.mem.readSize .q (address f i) := by
    change a.mem.readSize .q (address f i) = _
    rw [mem]
    exact readOtherWord _ _ _ (apart.elim Or.inr Or.inl) (by decide) hi
  have kept : SavedWords p t :=
    ⟨(same 40 (by decide) (by decide)).trans saved.input,
     (same 48 (by decide) (by decide)).trans saved.found,
     (same 56 (by decide) (by decide)).trans saved.signature⟩
  have beforePush : (t.regs.set .rsp (t.regs.rsp - 8)).rsp = p.sp - 80 := by
    change s.regs.rsp - 8#64 = p.sp - 80#64
    rw [rsp]
    change p.sp - 72#64 - 8#64 = p.sp - 80#64
    bv_omega
  have prepared : Prepared p {t with regs := t.regs.set .rsp (t.regs.rsp - 8)} s.regs.rax.toNat 32 := by
    refine ⟨?_, beforePush, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change a.mem.readSize .q (s.regs.rsp + 40) = _
      rw [rsp]
      exact kept.input
    · change s.regs.rsp = s.regs.rsp - 8#64 + 8#64
      bv_omega
    · change s.regs.rsp + 32#64 = s.regs.rsp - 8#64 + 40#64
      bv_omega
    · change a.mem.readSize .q (s.regs.rsp + 56) + 32 = _
      rw [rsp]
      change t.mem.readSize .q (address f 56) + 32 = _
      rw [kept.signature]
      rfl
    · rw [beforePush, ← frameAsStack p 0, same 0 (by decide) (by decide), address_zero]
      exact count
    · rw [beforePush, ← frameAsStack p 8]
      change (a.mem.readSize .q (address f 8)).toNat = _
      rw [mem, readWordWrite]
    · rw [beforePush, ← frameAsStack p 16, same 16 (by decide) (by decide)]
      exact nextCapacity
    · rw [beforePush, ← frameAsStack p 24, same 24 (by decide) (by decide)]
      exact magnitudeCapacity
  exact ⟨t, run, rfl, rsp, remains, abi, prepared, kept, mem.symm ▸ localFrame, mem.symm ▸ frame⟩

end Quic.DerSigGet.X86_64

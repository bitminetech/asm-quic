import Proofs.QuicDerSigGetX86_64Header
import Proofs.QuicDerSigGetX86_64Nested

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero address_add region)
open Quic.DerIntGet.X86_64 (ByteFrame atPC reg write store readWordWrite)
open Quic.Put24.Contract (Load)

structure SavedWords (p : Public) (s : Cpu) : Prop where
  input : s.mem.readSize .q (address (frameAddress p) 40) = p.input
  found : s.mem.readSize .q (address (frameAddress p) 48) = p.found
  signature : s.mem.readSize .q (address (frameAddress p) 56) = p.signature

def firstSetupTrace (p : Public) : List Access :=
  let f := frameAddress p
  [⟨address p.entry 82, none, some (f, 8)⟩, ⟨address p.entry 86, none, some (address f 8, 8)⟩,
   ⟨address p.entry 95, none, some (address f 16, 8)⟩, ⟨address p.entry 104, none, some (address f 24, 8)⟩,
   ⟨address p.entry 113, none, none⟩, ⟨address p.entry 116, none, none⟩]

theorem prepareFirst {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) {s : Cpu}
    (pc : s.rip = address l.actualEntry 82) (ready : HeaderState (key (os := os) l g.cpu) s g.cpu.mem)
    (scope : ByteFrame (key (os := os) l g.cpu).stackWritable.Contains g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (firstSetupTrace p) s t ∧
      t.rip = address p.entry 121 ∧ t.regs.rsp = frameAddress p ∧ t.ms = none ∧ Frame s t ∧
      Prepared p {t with regs := t.regs.set .rsp (t.regs.rsp - 8)} 2 0 ∧
      SavedWords p t ∧ ByteFrame p.stackWritable.Contains g.cpu.mem t.mem := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let f := frameAddress p
  let a := scalar b s 19
  let c := scalar b a 20
  let d := scalar b c 21
  let e := scalar b d 22
  let u := scalar b e 23
  let t := scalar b u 24
  let m0 := s.mem.writeSize .q (address f 0) s.regs.r8
  let m1 := m0.writeSize .q (address f 8) 2
  let m2 := m1.writeSize .q (address f 16) 8
  let m3 := m2.writeSize .q (address f 24) 32
  have sp : s.regs.rsp = f := ready.rsp
  have mem0 : a.mem = m0 := by
    change s.mem.writeSize .q s.regs.rsp (s.regs.r8 &&& BitVec.allOnes 64) = m0
    rw [BitVec.and_allOnes, sp]
    simp only [m0, address_zero]
  have mem1 : c.mem = m1 := by
    change a.mem.writeSize .q (s.regs.rsp + 8) 2 = m1
    rw [mem0, sp]
    rfl
  have mem2 : d.mem = m2 := by
    change c.mem.writeSize .q (s.regs.rsp + 16) 8 = m2
    rw [mem1, sp]
    rfl
  have mem3 : e.mem = m3 := by
    change d.mem.writeSize .q (s.regs.rsp + 24) 32 = m3
    rw [mem2, sp]
    rfl
  have frame0 := scope.trans (stackWrite h.geometry (i := 0) (by decide) s.mem s.regs.r8)
  have frame1 := frame0.trans (stackWrite h.geometry (i := 8) (by decide) m0 2)
  have frame2 := frame1.trans (stackWrite h.geometry (i := 16) (by decide) m1 8)
  have frame3 := frame2.trans (stackWrite h.geometry (i := 24) (by decide) m2 32)
  have image {m : Mem} (r : ByteFrame p.stackWritable.Contains g.cpu.mem m) :
      HasImage b m := wrapperImageOfFrame h (r.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  have block : BlockReady b [19,20,21,22,23,24] s :=
    ⟨by decide, pc, image scope, by intro impossible; contradiction,
      by decide, rfl, mem0.symm ▸ image frame0, by intro impossible; contradiction,
      by decide, rfl, mem1.symm ▸ image frame1, by intro impossible; contradiction,
      by decide, rfl, mem2.symm ▸ image frame2, by intro impossible; contradiction,
      by decide, rfl, mem3.symm ▸ image frame3, by intro impossible; contradiction,
      by decide, rfl, mem3.symm ▸ image frame3, by intro impossible; contradiction, trivial⟩
  have code := codeCanonical h
  obtain ⟨steps, frame, live⟩ := blockExec (integer := integerActual l) block ready.live code.1 code.2
  have trace : blockTrace b [19,20,21,22,23,24] s = firstSetupTrace p := by
    change [Access.mk s.rip none (some (({base := some .rsp} : Ea).addr s _, 8)),
      ⟨address b 86, none, some (({base := some .rsp, disp := 8} : Ea).addr a _, 8)⟩,
      ⟨address b 95, none, some (({base := some .rsp, disp := 16} : Ea).addr c _, 8)⟩,
      ⟨address b 104, none, some (({base := some .rsp, disp := 24} : Ea).addr d _, 8)⟩,
      ⟨address b 113, none, none⟩, ⟨address b 116, none, none⟩] = _
    simp [firstSetupTrace, a, c, d, scalar, atPC, store, pc, Ea.addr, Ea.offset, Regs.get,
      Scale.toVal, sp, address, f, b, p, key]
  rw [trace] at steps
  have finishMem : t.mem = m3 := mem3
  have saved (i : Nat) (hi : i ∈ [40,48,56]) :
      t.mem.readSize .q (address f i) = s.mem.readSize .q (address f i) := by
    have lo : 40 ≤ i := by simp at hi; rcases hi with rfl | rfl | rfl <;> decide
    have high : i ≤ 72 := by simp at hi; rcases hi with rfl | rfl | rfl <;> decide
    rw [finishMem]
    unfold m3 m2 m1 m0
    repeat rw [readOtherWord _ _ _ (Or.inl (by omega)) (by decide) high]
  have preserved : SavedWords p t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [saved 40 (by decide), ready.mem, readSavedInput]
    · rw [saved 48 (by decide), ready.mem, readSavedFound]
    · rw [saved 56 (by decide), ready.mem, readSavedSignature]
  have afterPC : t.rip = address p.entry 121 := rfl
  have afterSP : t.regs.rsp = f := sp
  have beforePush : (t.regs.set .rsp (t.regs.rsp - 8)).rsp = p.sp - 80 := by
    change t.regs.rsp - 8#64 = p.sp - 80#64
    rw [afterSP]
    change p.sp - 72#64 - 8#64 = p.sp - 80#64
    bv_omega
  have prepared : Prepared p {t with regs := t.regs.set .rsp (t.regs.rsp - 8)} 2 0 := by
    refine ⟨ready.input, beforePush, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change t.regs.rsp = address (t.regs.rsp - 8) 8
      change t.regs.rsp = t.regs.rsp - 8#64 + 8#64
      bv_omega
    · change t.regs.rsp + 32#64 = address (t.regs.rsp - 8) 40
      change t.regs.rsp + 32#64 = t.regs.rsp - 8#64 + 40#64
      bv_omega
    · rw [address_zero]
      exact ready.signature
    · rw [beforePush, ← frameAsStack p 0, finishMem]
      unfold m3 m2 m1 m0
      rw [readOtherWord _ _ _ (by decide) (by decide) (by decide),
        readOtherWord _ _ _ (by decide) (by decide) (by decide),
        readOtherWord _ _ _ (by decide) (by decide) (by decide), readWordWrite]
      exact ready.count
    · rw [beforePush, ← frameAsStack p 8, finishMem]
      unfold m3 m2 m1
      rw [readOtherWord _ _ _ (by decide) (by decide) (by decide),
        readOtherWord _ _ _ (by decide) (by decide) (by decide), readWordWrite]
      rfl
    · rw [beforePush, ← frameAsStack p 16, finishMem]
      unfold m3 m2
      rw [readOtherWord _ _ _ (by decide) (by decide) (by decide), readWordWrite]
      rfl
    · rw [beforePush, ← frameAsStack p 24, finishMem]
      unfold m3
      rw [readWordWrite]
      rfl
  exact ⟨t, steps, afterPC, afterSP, live, frame, prepared, preserved, finishMem.symm ▸ frame3⟩

end Quic.DerSigGet.X86_64

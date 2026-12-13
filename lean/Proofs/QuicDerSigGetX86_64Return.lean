import Proofs.QuicDerSigGetX86_64Setup

set_option maxRecDepth 10000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add region callReturn)
open Quic.DerIntGet.X86_64 (ByteFrame atPC write store returned logical reg arithmetic)
open Quic.Put24.Contract (Load)

def publicationTrace (p : Public) : List Access :=
  [⟨address p.entry 195, some (address (frameAddress p) 48, 8), none⟩,
   ⟨address p.entry 200, none, some (p.found, 8)⟩, ⟨address p.entry 203, none, none⟩,
   ⟨address p.entry 205, none, none⟩, ⟨address p.entry 209, some (p.sp, 8), none⟩]

theorem publishReturn {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) {s : Cpu}
    (pc : s.rip = address l.actualEntry 195) (live : s.ms = none)
    (rsp : s.regs.rsp = frameAddress (key (os := os) l g.cpu))
    (foundPointer : let p := key (os := os) l g.cpu
      s.mem.readSize .q (address (frameAddress p) 48) = p.found)
    (enough : 8 ≤ (key (os := os) l g.cpu).foundCapacity)
    (scope : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (publicationTrace p) s t ∧
      t.rip = callReturn l ∧ t.regs.rsp = p.sp + 8 ∧ t.ms = none ∧ Frame s t ∧
      t.regs.rax = 0 ∧ t.mem.readSize .q p.found = s.regs.rax ∧
      ByteFrame (region p.found 8).Contains s.mem t.mem := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let a := scalar b s 44
  let c := scalar b a 45
  let d := scalar b c 46
  let x := scalar b d 47
  let t := scalar b x 48
  have ptr : a.regs.rdx = p.found := by
    change s.mem.readSize .q (s.regs.rsp + 48#64) = p.found
    rw [rsp]
    exact foundPointer
  have afterStore : c.mem = s.mem.writeSize .q p.found s.regs.rax := by
    change s.mem.writeSize .q a.regs.rdx (s.regs.rax &&& BitVec.allOnes 64) = _
    rw [ptr, BitVec.and_allOnes]
  have enoughExtent := Nat.le_trans enough h.geometry.declared.2.1
  have validOutput : (region p.found g.extents.found).Valid := h.geometry.valid _ (by simp [p])
  have frame : ByteFrame (region p.found 8).Contains s.mem c.mem := by
    rw [afterStore]
    apply ByteFrame.word
    exact fun i hi => Quic.DerIntGet.contains_of_index _ (Quic.DerIntGet.valid_mono enoughExtent validOutput) hi
  have originalImage := wrapperImageOfFrame h scope
  have imageRange := h.geometry.valid (region p.entry imageX86_64.length) (by simp [p])
  have image : HasImage b c.mem := by
    intro i hi
    rw [← originalImage i hi]
    apply frame
    intro overlap
    exact h.geometry.exclusive (region p.found g.extents.found) (by simp [p])
      (region p.entry imageX86_64.length) (by simp [p]) _
      (Quic.DerIntGet.contains_mono enoughExtent overlap)
      (Quic.DerIntGet.contains_of_index _ imageRange hi)
  have removeFrame : x.regs.rsp = p.sp := by
    change s.regs.rsp + 72#64 = p.sp
    rw [rsp]
    change p.sp - 72#64 + 72#64 = p.sp
    bv_omega
  have retWord : x.mem.readSize .q x.regs.rsp = callReturn l := by
    rw [removeFrame]
    change c.mem.readSize .q p.sp = _
    have agrees := readReturn h.geometry scope
    rw [← h.returnWord]
    change c.mem.readSize .q p.sp = g.cpu.mem.readSize .q p.sp
    suffices same : c.mem.readSize .q p.sp = s.mem.readSize .q p.sp from same.trans agrees
    apply wordAgreement
    intro i hi
    apply frame
    intro onFound
    have pointer : address (p.sp - 80) 80 = p.sp := by
      change p.sp - 80#64 + 80#64 = p.sp
      bv_omega
    have onStack : (p.stack os.profile).Contains (address p.sp i) := by
      rw [← pointer, address_add]
      simpa [Public.stack, stackSizes os] using Quic.DerIntGet.contains_of_index _
        (stackValid h.geometry) (show 80+i < 88 by omega)
    exact h.geometry.writableDisjoint.2.1 _ (Quic.DerIntGet.contains_mono enoughExtent onFound) onStack
  have ready : BlockReady b [44,45,46,47,48] s :=
    ⟨by decide, pc, originalImage, by intro impossible; contradiction,
      by decide, rfl, originalImage, by intro impossible; contradiction,
      by decide, rfl, image, by intro impossible; contradiction,
      by decide, rfl, image, by intro impossible; contradiction,
      by decide, rfl, image, by intro _; rw [retWord]; exact h.returnCanonical, trivial⟩
  have code := codeCanonical h
  obtain ⟨run, abi, remains⟩ := blockExec (integer := integerActual l) ready live code.1 code.2
  have trace : blockTrace b [44,45,46,47,48] s = publicationTrace p := by
    change [Access.mk s.rip (some (({base := some .rsp, disp := 48} : Ea).addr s _, 8)) none,
      ⟨address b 200, none, some (({base := some .rdx} : Ea).addr a _, 8)⟩,
      ⟨address b 203, none, none⟩, ⟨address b 205, none, none⟩,
      ⟨address b 209, some (x.regs.rsp, 8), none⟩] = _
    simp [publicationTrace, pc, Ea.addr, Ea.offset, Regs.get, Scale.toVal, rsp,
      ptr, removeFrame, address, b, p, key]
  rw [trace] at run
  have finishSP : t.regs.rsp = p.sp + 8 := by
    change x.regs.rsp + 8 = _
    rw [removeFrame]
  have found : t.mem.readSize .q p.found = s.regs.rax := by
    change c.mem.readSize .q p.found = _
    rw [afterStore]
    exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
  exact ⟨t, run, retWord, finishSP, remains, abi, rfl, found, frame⟩

end Quic.DerSigGet.X86_64

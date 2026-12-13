import Proofs.QuicDerSigGetX86_64Setup

set_option maxRecDepth 10000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero address_add region callReturn)
open Quic.DerIntGet.X86_64 (ByteFrame atPC write store returned logical reg arithmetic branch compareExpectedTag)
open Quic.Put24.Contract (Load)

def rejectMarkerTrace (p : Public) : List Access :=
  [⟨address p.entry 193, none, none⟩]

theorem rejectMarker {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : Cpu} (atReject : s.rip = address l.actualEntry 193) (live : s.ms = none)
    (scope : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (rejectMarkerTrace p) s t ∧
      t.rip = address p.entry 195 ∧ t.regs.rax = 0 ∧ t.mem = s.mem ∧
      t.regs.rsp = s.regs.rsp ∧ t.ms = none ∧ Frame s t := by
  have code := codeCanonical h
  have ready : BlockReady l.actualEntry [43] s :=
    ⟨by decide, atReject, wrapperImageOfFrame h scope, by intro impossible; contradiction, trivial⟩
  obtain ⟨run, frame, remains⟩ := blockExec (integer := integerActual l) ready live code.1 code.2
  change Executes l.actualEntry (integerActual l) [Access.mk s.rip none none] s _ at run
  rw [atReject] at run
  exact ⟨_, run, rfl, rfl, rfl, rfl, remains, frame⟩

def finishTrace (p : Public) (accepted : Bool) : List Access :=
  [⟨address p.entry 168, some (address (frameAddress p) 32, 8), none⟩,
   ⟨address p.entry 173, some (frameAddress p, 8), none⟩, ⟨address p.entry 177, none, none⟩] ++
  (if accepted then [⟨address p.entry 179, none, none⟩, ⟨address p.entry 184, none, none⟩]
   else rejectMarkerTrace p)

theorem finishMarker {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : Cpu} (pc : s.rip = address l.actualEntry 168) (live : s.ms = none)
    (rsp : s.regs.rsp = frameAddress (key (os := os) l g.cpu))
    (count : (s.mem.readSize .q (frameAddress (key (os := os) l g.cpu))).toNat = (key (os := os) l g.cpu).count)
    (scope : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    let next := s.mem.readSize .q (address (frameAddress p) 32)
    let accepted := decide (next.toNat = p.count)
    ∃ t, Executes l.actualEntry (integerActual l) (finishTrace p accepted) s t ∧
      t.rip = address p.entry 195 ∧ t.regs.rax = (if accepted then 1 else 0) ∧
      t.mem = s.mem ∧ t.regs.rsp = frameAddress p ∧ t.ms = none ∧ Frame s t := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let next := s.mem.readSize .q (address (frameAddress p) 32)
  let a := scalar b s 36
  let c := scalar b a 37
  let d := scalar b c 38
  have nextRead : a.regs.rax = next := by
    change s.mem.readSize .q (s.regs.rsp + 32) = _
    rw [rsp]
    rfl
  have condition : Cc.ne.eval c.flags = decide (next.toNat ≠ p.count) := by
    change Cc.ne.eval (Flags.sub .q a.regs.rax (s.mem.readSize .q s.regs.rsp) _) = _
    rw [compareExpectedTag, nextRead, rsp, count]
  have destination : d = atPC b (if next.toNat = p.count then 179 else 193) c := by
    unfold d scalar branch
    rw [condition]
    by_cases accepted : next.toNat = p.count <;> simp [accepted]
  have keepsMem : d.mem = s.mem := by rw [destination]; rfl
  have keepsRsp : d.regs.rsp = frameAddress p := by rw [destination]; exact rsp
  have img := wrapperImageOfFrame h scope
  have code := codeCanonical h
  have ready : BlockReady b [36,37,38] s :=
    ⟨by decide, pc, img, by intro impossible; contradiction,
      by decide, rfl, img, by intro impossible; contradiction,
      by decide, rfl, img, by intro impossible; contradiction, trivial⟩
  obtain ⟨head, headFrame, headLive⟩ := blockExec (integer := integerActual l) ready live code.1 code.2
  let headEvents : List Access :=
    [⟨address p.entry 168, some (address (frameAddress p) 32, 8), none⟩,
     ⟨address p.entry 173, some (frameAddress p, 8), none⟩, ⟨address p.entry 177, none, none⟩]
  have trace : blockTrace b [36,37,38] s = headEvents := by
    change [Access.mk s.rip (some (({base := some .rsp, disp := 32} : Ea).addr s _, 8)) none,
      ⟨address b 173, some (({base := some .rsp} : Ea).addr a _, 8), none⟩, ⟨address b 177, none, none⟩] = _
    simp [headEvents, a, scalar, atPC, write, pc, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Scale.toVal, rsp, address, b, p, key]
  rw [trace] at head
  change ∃ t, Executes b (integerActual l) (finishTrace p (decide (next.toNat = p.count))) s t ∧
    t.rip = address p.entry 195 ∧ t.regs.rax = (if decide (next.toNat = p.count) then 1 else 0) ∧
    t.mem = s.mem ∧ t.regs.rsp = frameAddress p ∧ t.ms = none ∧ Frame s t
  by_cases accepted : next.toNat = p.count
  · have yesPC : d.rip = address b 179 := by rw [destination, if_pos accepted]; rfl
    have imgD : HasImage b d.mem := by rw [keepsMem]; exact img
    have tail : BlockReady b [39,40] d :=
      ⟨by decide, yesPC, imgD, by intro impossible; contradiction,
        by decide, rfl, imgD, by intro impossible; contradiction, trivial⟩
    obtain ⟨run, abi, remains⟩ := blockExec (integer := integerActual l) tail headLive code.1 code.2
    change Executes b (integerActual l) [Access.mk d.rip none none, ⟨address b 184, none, none⟩] d _ at run
    rw [yesPC] at run
    have result := append head run
    simp only [accepted, decide_true, if_true, finishTrace]
    exact ⟨_, result, rfl, rfl, keepsMem, keepsRsp, remains, headFrame.trans abi⟩
  · have noPC : d.rip = address b 193 := by rw [destination, if_neg accepted]; rfl
    have atD : ByteFrame (LocalWrites p g.extents) g.cpu.mem d.mem := by rw [keepsMem]; exact scope
    obtain ⟨t, run, rip, mark, same, stack, remains, abi⟩ := rejectMarker h noPC headLive atD
    have result := append head run
    simp only [accepted, decide_false, if_false, finishTrace]
    exact ⟨t, result, rip, mark, same.trans keepsMem, stack.trans keepsRsp, remains, headFrame.trans abi⟩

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

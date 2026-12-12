import Proofs.QuicAssignIDsX86Fetch
import Proofs.QuicStreamCreditX86_64Steps

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamCredit.X86_64 (move flagsAt memAt pcAt allOnes)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def site (base : Address) (i : Nat) : Address := address base (offsets[i]?.getD 0)

def idle (base : Address) (i n : Nat) : Access := ⟨site base i, n, none, none⟩
def readAt (base : Address) (i n : Nat) (a : Address) : Access := ⟨site base i, n, some (a,8), none⟩

theorem readyEntry {os : OS} {l : Load os.profile} {s : Guest}
    (h : Loaded os l s) : Ready l.actualEntry (returnPC l) s.machine := by
  refine ⟨h.image, h.live, ?_⟩
  intro i eq
  have hf : Fits (codeRegion os.profile (key (os := os) l s)) l.actualEntry (fetchExtent os.profile) :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  have check : ∀ j : Fin offsets.length, offsets[j.val] < 107 := by decide +kernel
  have bound : offsets[i.val] < fetchExtent os.profile := by
    cases os <;> exact check i
  have inside := containsByte hf h.geometry.validCode bound
  apply h.geometry.resume
  change (codeRegion os.profile (key (os := os) l s)).Contains (returnPC l)
  rw [← eq]
  exact inside

theorem nextCanonical {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    (i : Fin offsets.length) : canonical (atSite l.actualEntry i) = true := by
  have check : ∀ j : Fin offsets.length, offsets[j.val] < image.length := by decide +kernel
  exact h.codeCanonical _ (check i)

def setupTrace (base : Address) (b : Layout) : List Access :=
  [readAt base 0 3 b.offset, idle base 1 3,
    readAt base 2 7 (address b.state streamTableOffset), readAt base 3 7 b.openedWord]

theorem addMem (s : Cpu) (dst src : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.mem {base := some src, disp := disp}), n⟩ s =
      let b := s.mem.readSize .q (s.regs.get src + (↑disp : Val))
      let a := s.regs.get dst
      move (flagsAt s (Flags.add .q a b s.flags) (address s.rip n)) dst (a + b)
        (address s.rip n) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes, Value.writeView, Flags.addResult, address]
  try (cases dst <;> rfl)

theorem cmpMem (s : Cpu) (dst src : GPR) (disp : Int) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg dst) (.mem {base := some src, disp := disp}), 7⟩ s =
      flagsAt s (Flags.sub .q (s.regs.get dst)
        (s.mem.readSize .q (s.regs.get src + (↑disp : Val))) s.flags) (address s.rip 7) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.trunc, Size.mask, allOnes, address]

theorem setup {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Walk l.actualEntry (returnPC l) (setupTrace l.actualEntry s.layout) s.machine t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 4 ∧
      t.mem = s.machine.mem ∧ t.regs.rsi = s.layout.conn ∧
      t.regs.rdi = address s.layout.state s.layout.streamOffset ∧
      t.regs.rcx = BitVec.ofNat 64 s.input.opened ∧ t.regs.rsp = s.machine.regs.rsp := by
  let b := s.layout
  let e := l.actualEntry
  let a := s.machine
  let t₁ := move a .rsi (.ofNat 64 b.connOffset) (site e 1)
  let t₂ := move (flagsAt t₁ (Flags.add .q (.ofNat 64 b.connOffset) b.state t₁.flags)
    (site e 2)) .rsi b.conn (site e 2)
  let t₃ := move (flagsAt t₂ (Flags.add .q b.state (.ofNat 64 b.streamOffset) t₂.flags)
    (site e 3)) .rdi (address b.state b.streamOffset) (site e 3)
  let t := move t₃ .rcx (.ofNat 64 s.input.opened) (site e 4)
  have ready := readyEntry h
  have r₁ : Ready e (returnPC l) t₁ := ⟨ready.loaded, ready.live, ready.apart⟩
  have r₂ : Ready e (returnPC l) t₂ := ⟨ready.loaded, ready.live, ready.apart⟩
  have r₃ : Ready e (returnPC l) t₃ := ⟨ready.loaded, ready.live, ready.apart⟩
  have loc : a.regs.rsi = b.offset := h.argLocator
  have ptr : a.regs.rdi = b.state := h.argState
  have pc : a.rip = e := h.pc
  have locator : a.mem.readSize .q b.offset = .ofNat 64 b.connOffset := h.layout.locatorWord
  have table : a.mem.readSize .q (address b.state streamTableOffset) = .ofNat 64 b.streamOffset :=
    h.layout.streamTableWord
  have count : a.mem.readSize .q b.openedWord = .ofNat 64 s.input.opened := h.layout.countWord
  have w₀ : Walk e (returnPC l) [readAt e 0 3 b.offset] a t₁ := by
    apply atStep (i := ⟨0, by decide⟩) ready
    · simpa [atSite, offsets, address] using pc
    · change observe ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}),3⟩ a = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, pc, loc, readAt, site, offsets, address]
    · change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := ↑(0 : Int)}),3⟩ a = t₁
      rw [Quic.StreamCredit.X86_64.load a .rsi .rsi 0 3 ready.live]
      simpa [Regs.get, loc, show ((↑(0 : Int) : Word)) = 0 by rfl, locator, pc, site, offsets, address, t₁]
  have w₁ : Walk e (returnPC l) [idle e 1 3] t₁ t₂ := by
    apply atStep (i := ⟨1, by decide⟩) r₁ rfl
    · rfl
    · change step ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩ t₁ = t₂
      rw [Quic.StreamCredit.X86_64.add _ _ _ _ r₁.live]
      simp [t₂, t₁, move, ptr, Regs.get, Regs.set, flagsAt, Layout.conn, site, offsets,
        address, BitVec.add_comm]
      bv_omega
  have w₂ : Walk e (returnPC l) [readAt e 2 7 (address b.state streamTableOffset)] t₂ t₃ := by
    apply atStep (i := ⟨2, by decide⟩) r₂ rfl
    · change observe ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdi, disp := ↑(928 : Int)}),7⟩ t₂ = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, t₂, t₁, move, flagsAt, Regs.set, ptr, site, offsets, readAt,
        streamTableOffset, address]
      rfl
    · change step ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdi, disp := ↑(928 : Int)}),7⟩ t₂ = t₃
      rw [addMem t₂ .rdi .rdi 928 7 r₂.live]
      have ptr₂ : t₂.regs.rdi = b.state := ptr
      have read₂ : t₂.mem.readSize .q (b.state + (928 : Word)) = .ofNat 64 b.streamOffset := table
      have next : t₂.rip + 7#64 = site e 3 := by
        change address (address e 6) 7 = address e 13
        exact address_add e 6 7
      simp only [Regs.get, ptr₂, show ((↑(928 : Int) : Word)) = 928 by rfl, read₂, next, t₃, address]
  have w₃ : Walk e (returnPC l) [readAt e 3 7 b.openedWord] t₃ t := by
    apply atStep (i := ⟨3, by decide⟩) r₃ rfl
    · change observe ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := ↑(2152 : Int)}),7⟩ t₃ = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, t₃, t₂, move, flagsAt, Regs.set, site, offsets, readAt,
        Layout.openedWord, openedOffset, address]
      rfl
    · change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := ↑(2152 : Int)}),7⟩ t₃ = t
      rw [Quic.StreamCredit.X86_64.load t₃ .rcx .rsi 2152 7 r₃.live]
      have conn₃ : t₃.regs.rsi = b.conn := rfl
      have read₃ : t₃.mem.readSize .q (b.conn + (2152 : Word)) = .ofNat 64 s.input.opened := count
      have next : t₃.rip + 7#64 = site e 4 := by
        change address (address e 13) 7 = address e 20
        exact address_add e 13 7
      simp only [Regs.get, conn₃, show ((↑(2152 : Int) : Word)) = 2152 by rfl, read₃, next, t]
  exact ⟨t, w₀.append (w₁.append (w₂.append w₃)), ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Quic.AssignIDs.X86_64

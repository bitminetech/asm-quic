import Proofs.QuicCryptoUnackedX86Advance

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def framePtr (b : Layout) (j i : Nat) : Address :=
  address (b.slot j) (frameOffset i)

def offsetTrace (base : Address) (b : Layout) (j i : Nat) : List Access :=
  [readAt base 27 4 (address (b.slot j) (packedOffset i)),
    idle base 28 4, idle base 29 4, idle base 30 3, idle base 31 4]

private theorem keepSetRax (s : Cpu) (val pc : Val) :
    Kept s (set s .rax val pc) [.rax] := by
  intro r no
  cases r <;> first | rfl | exact False.elim (no (by simp))

private theorem keepShiftRax (s : Cpu) (k : ShiftKind) (n : Nat) (pc : Val) :
    Kept s (shifted s k .rax n pc) [.rax] := by
  intro r no
  cases r <;> first | rfl | exact False.elim (no (by simp))

theorem readOffset {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 27) (mem : a.mem = savedMemory s.machine)
    {j i : Nat} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (idx : i < (s.layout.record s.slots j).frames.length)
    (ptr : a.regs.rbx = framePtr s.layout j i)
    (kind : ((s.layout.record s.slots j).frames[i]).kind = 1) :
    ∃ t, Walk l.actualEntry (returnPC l) [readAt l.actualEntry 27 4 (address (s.layout.slot j) (packedOffset i))] a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 28 ∧ t.mem = a.mem ∧
      t.regs.rax = ((s.layout.record s.slots j).frames[i]).offsetAndLength.toBitVec ∧
      Kept a t [.rax] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let b := s.layout
  let frame := (b.record s.slots j).frames[i]
  let a1 := set a .rax frame.offsetAndLength.toBitVec (site base 28)
  have addr : a.regs.get .rbx + 8 = address (b.slot j) (packedOffset i) := by
    change a.regs.rbx + 8#64 = _
    rw [ptr]
    change address (address (b.slot j) (24 + 16 * i)) 8 = _
    rw [address_add]
    congr 1
    simp [packedOffset]
    omega
  have limit := h.wellFormed.frameLimit j row live space
  have rd : a.mem.readSize .q (address (b.slot j) (packedOffset i)) =
      frame.offsetAndLength.toBitVec := by
    have fp : fits b.stateRegion (address (b.slot j) (packedOffset i)) 8 := by
      apply fit_slot h.wellFormed row (by decide)
      change 32 + 16 * i + 8 ≤ 128
      omega
    exact (loadedWord h (.inl fp) mem).trans (h.layout.packed j row live space i idx kind)
  have p1 : Walk base stop [readAt base 27 4 (address (b.slot j) (packedOffset i))] a a1 := by
    have p := stepLoad (i := 27) (by decide) .rax .rbx 8 4 rfl ready here (address_add base 105 4)
    rw [addr, rd] at p
    exact p
  exact ⟨a1, p1, readySet ready .rax frame.offsetAndLength.toBitVec (site base 28), rfl,
    rfl, rfl, keepSetRax a _ _, keepControlled (keepSetRax a _ _) (by simp) rfl rfl rfl⟩

theorem shiftRax {base stop : Address} {a : Cpu} {i : Nat} (hi : i < offsets.length)
    (which : ShiftKind) (ins : (encodings[i]'(by exact hi)).2 =
      ⟨.shift which .q (.reg .rax) (.imm8 16), 4⟩)
    (ready : Ready base stop a) (here : a.rip = site base i)
    (next : address (site base i) 4 = site base (i+1)) :
    ∃ t, Walk base stop [idle base i 4] a t ∧ Ready base stop t ∧
      t.rip = site base (i+1) ∧ t.mem = a.mem ∧
      t.regs.rax = (match which with
        | .shl => a.regs.rax <<< (16 : Nat)
        | .shr => a.regs.rax >>> (16 : Nat)
        | .sar => Value.sar .q a.regs.rax 16) ∧ Kept a t [.rax] ∧ controlled a t := by
  let t := shifted a which .rax 16 (site base (i+1))
  have run : Walk base stop [idle base i 4] a t :=
    stepShift hi which .rax 16 4 ins ready here next (by decide)
  have keep : Kept a t [.rax] := keepShiftRax a which 16 _
  refine ⟨t, run, readyShift ready which .rax 16 _, rfl, rfl, ?_, keep, ?_⟩
  · cases which <;> rfl
  · exact keepControlled keep (by simp) (shiftDF a which .rax 16 _) rfl rfl

theorem maskOffset {base stop : Address} {a : Cpu} {frame : Frame}
    (ready : Ready base stop a) (here : a.rip = site base 28)
    (packed : a.regs.rax = frame.offsetAndLength.toBitVec) :
    ∃ t, Walk base stop [idle base 28 4, idle base 29 4] a t ∧
      Ready base stop t ∧ t.rip = site base 30 ∧ t.mem = a.mem ∧
      t.regs.rax = frame.offset.toBitVec ∧ Kept a t [.rax] ∧ controlled a t := by
  obtain ⟨m, wm, rm, pm, mm, left, km, fm⟩ :=
    shiftRax (i := 28) (by decide) .shl rfl ready here (address_add base 109 4)
  obtain ⟨t, wt, rt, pt, mt, right, kt, ft⟩ :=
    shiftRax (i := 29) (by decide) .shr rfl rm pm (address_add base 113 4)
  refine ⟨t, wm.append wt, rt, pt, mt.trans mm, ?_,
    fun r hr => (kt r hr).trans (km r hr), controlledTrans fm ft⟩
  change t.regs.rax = _
  rw [right]
  change (m.regs.rax >>> (16 : Nat)) = _
  rw [left]
  change ((a.regs.rax <<< (16 : Nat)) >>> (16 : Nat)) = _
  rw [packed, shiftLow48]
  exact packed_mask frame.offsetAndLength

theorem loadOffset {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 27) (mem : a.mem = savedMemory s.machine)
    {j i : Nat} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (idx : i < (s.layout.record s.slots j).frames.length)
    (ptr : a.regs.rbx = framePtr s.layout j i)
    (kind : ((s.layout.record s.slots j).frames[i]).kind = 1) :
    ∃ t, Walk l.actualEntry (returnPC l) (offsetTrace l.actualEntry s.layout j i |>.take 3) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 30 ∧ t.mem = a.mem ∧
      t.regs.rax = ((s.layout.record s.slots j).frames[i]).offset.toBitVec ∧
      Kept a t [.rax] ∧ controlled a t := by
  obtain ⟨b, wb, rb, pb, mb, pack, kb, fb⟩ := readOffset h ready here mem row live space idx ptr kind
  obtain ⟨t, wt, rt, pt, mt, cut, kt, ft⟩ := maskOffset rb pb pack
  exact ⟨t, wb.append wt, rt, pt, mt.trans mb, cut,
    fun r hr => (kt r hr).trans (kb r hr), controlledTrans fb ft⟩

theorem chooseOffset {os : OS} {l : Load os.profile}
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 30)
    {candidate best : UInt64}
    (offset : a.regs.rax = candidate.toBitVec) (current : a.regs.r9 = best.toBitVec) :
    ∃ t, Walk l.actualEntry (returnPC l) [idle l.actualEntry 30 3, idle l.actualEntry 31 4] a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 32 ∧ t.mem = a.mem ∧
      t.regs.r9 = (min best candidate).toBitVec ∧ Kept a t [.r9] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let a1 := flagsAt a (Flags.sub .q a.regs.rax a.regs.r9 a.flags) (site base 31)
  let t := set a1 .r9 (min best candidate).toBitVec (site base 32)
  have r1 : Ready base stop a1 := ⟨ready.loaded, ready.live, ready.apart⟩
  have p1 : Walk base stop [idle base 30 3] a a1 := by
    apply stepLocal (i := 30) (by decide) ready here
      (ins := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩) rfl
    · simp [observe, idle, here, base]
    · rw [cmpQ _ _ _ _ ready.live]
      have next : address a.rip 3 = site base 31 := here ▸ address_add base 117 3
      rw [next]
      rfl
  have p2 : Walk base stop [idle base 31 4] a1 t := by
    apply stepLocal (i := 31) (by decide) r1 rfl
      (ins := ⟨.cmov .b .q .r9 (.reg .rax), 4⟩) rfl rfl
    rw [cmovQ _ _ _ _ _ r1.live]
    have next : address a1.rip 4 = site base 32 := address_add base 120 4
    have ctrl : Cc.b.eval a1.flags = decide (a.regs.rax.toNat < a.regs.r9.toNat) := belowQ ..
    change set a1 .r9 (if Cc.b.eval a1.flags then a.regs.rax else a.regs.r9) _ = t
    rw [next, ctrl, offset, current]
    simp only [decide_eq_true_eq, minLT]
    rfl
  have keep : Kept a t [.r9] := by
    intro r nr
    cases r <;> first | rfl | exact False.elim (nr (by simp))
  exact ⟨t, p1.append p2, readySet r1 .., rfl, rfl, rfl, keep,
    keepControlled keep (by simp) rfl rfl rfl⟩

end Quic.CryptoUnacked.X86_64

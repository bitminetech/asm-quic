import Proofs.QuicCryptoUnackedX86Frames
import Proofs.QuicCryptoUnackedX86RecordHead

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def selectedTrace (base : Address) (b : Layout) (j : Nat) : List Access :=
  [readAt base 21 4 (address (b.slot j) frameCountOffset) 1, idle base 22 4]

theorem selectedRecord {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 21) (mem : a.mem = savedMemory s.machine)
    {j : Nat} (row : j < s.layout.count) (ptr : a.regs.rdi = s.layout.slot j)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space) :
    ∃ t, Walk l.actualEntry (returnPC l) (selectedTrace l.actualEntry s.layout j) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 23 ∧ t.mem = a.mem ∧
      t.regs.rcx = .ofNat 64 (s.layout.record s.slots j).frames.length ∧
      t.regs.rbx = framePtr s.layout j 0 ∧ Kept a t [.rcx, .rbx] ∧ controlled a t := by
  let b := s.layout
  let base := l.actualEntry
  let stop := returnPC l
  let packet := b.record s.slots j
  let addr := address (b.slot j) frameCountOffset
  let a1 := set a .rcx (.ofNat 64 packet.frames.length) (site base 22)
  let t := set a1 .rbx (framePtr b j 0) (site base 23)
  have r1 := readySet ready .rcx (.ofNat 64 packet.frames.length) (site base 22)
  have arg : a.regs.rdi + 20#64 = addr := by rw [ptr]; rfl
  have val : a.mem.read addr = BitVec.ofNat 8 packet.frames.length := by
    have loc : fits b.stateRegion addr 1 := fit_slot h.wellFormed row (by decide) (by decide)
    rw [mem, savedFrame h (r := b.stateRegion) (by simp [b]) (Fits.contains loc (by decide))]
    exact h.layout.frameCount j row live space
  have p1 : Walk base stop [readAt base 21 4 addr 1] a a1 := by
    apply stepLocal (i := 21) (by decide) ready here
      (ins := ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, disp := 20}), 4⟩) rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, arg, here, readAt, base]
    · have next : address a.rip 4 = site base 22 := here ▸ address_add base 88 4
      have mval : a.readOperand .b (address a.rip 4) (.mem {base := some .rdi, disp := 20}) =
          (BitVec.ofNat 8 packet.frames.length).setWidth 64 := by
        rw [memoryByte a .rdi 20 (address a.rip 4)]
        have g : a.regs.get .rdi + 20 = addr := arg
        rw [g, val]
      have limit : packet.frames.length ≤ 6 := h.wellFormed.frameLimit j row live space
      simp only [step, Cpu.stopped, ready.live, Option.isSome_none, Bool.false_eq_true,
        if_false, Op.lockIllegal, Bool.or_false]
      change (a.setReg .d .rcx (Value.zext .b (a.readOperand .b (address a.rip 4)
        (.mem {base := some .rdi, disp := 20})))).setRip (address a.rip 4) = _
      rw [mval, next]
      have put : (a.setReg .d .rcx (Value.zext .b
          (BitVec.ofNat 8 packet.frames.length |>.setWidth 64))).regs =
          a1.regs := by
        simp [Cpu.setReg, Value.zext, Value.trunc, Value.writeView, Size.mask, a1, set]
        congr 1
        rw [BitVec.toNat_eq]
        simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        change packet.frames.length % 256 % 2^64 &&& 255 &&& 4294967295 = packet.frames.length % 2^64
        simp only [show 255 = 2^8-1 by decide, show 4294967295 = 2^32-1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.mod_eq_of_lt (by omega : packet.frames.length < 256),
          Nat.mod_eq_of_lt (by omega : packet.frames.length < 2^64)]
        omega
      change {a with
        regs := (a.setReg .d .rcx (Value.zext .b
          (BitVec.ofNat 8 packet.frames.length |>.setWidth 64))).regs
        rip := site base 22} = a1
      rw [put]
  have live1 : a1.ms = none := ready.live
  have p2 : Walk base stop [idle base 22 4] a1 t := by
    apply stepLocal (i := 22) (by decide) r1 rfl
      (ins := ⟨.lea .q .rbx {base := some .rdi, disp := 24}, 4⟩) rfl rfl
    have next : a1.rip + 4#64 = site base 23 := address_add base 92 4
    have p : a1.regs.rdi + 24#64 = framePtr b j 0 := by
      change a.regs.rdi + 24#64 = _
      rw [ptr]
      rfl
    have eff : step ⟨.lea .q .rbx {base := some .rdi, disp := 24}, 4⟩ a1 =
        set a1 .rbx (a1.regs.rdi + 24#64) (a1.rip + 4#64) := by
      simp [step, Cpu.stopped, live1, Op.lockIllegal, Cpu.setReg, Cpu.setRip, Ea.offset,
        Regs.get, Value.writeView, set]
    rw [eff, next, p]
  have keep : Kept a t [.rcx, .rbx] := by
    intro r no
    cases r <;> first | rfl | exact False.elim (no (by simp))
  exact ⟨t, p1.append p2, readySet r1 .., rfl, rfl, rfl, rfl, keep,
    keepControlled keep (by simp) rfl rfl rfl⟩


def liveTrace (base : Address) (b : Layout) (j : Nat) : List Access :=
  [readAt base 17 4 (address (b.slot j) flagsOffset) 1, idle base 18 2]

def spaceTrace (base : Address) (b : Layout) (j : Nat) : List Access :=
  [readAt base 19 4 (address (b.slot j) spaceOffset) 1, idle base 20 2]

def recordTrace (base : Address) (b : Layout) (j : Nat) (shape : RecordShape) : List Access :=
  liveTrace base b j ++ match shape with
    | .dead => []
    | .unrelated => spaceTrace base b j
    | .selected refs => spaceTrace base b j ++ selectedTrace base b j ++ framesTrace base b j 0 refs

theorem inspectRecord {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 17) (mem : a.mem = savedMemory s.machine)
    {j : Nat} (row : j < s.layout.count) (ptr : a.regs.rdi = s.layout.slot j)
    (space : a.regs.r8 = s.layout.space.toBitVec.setWidth 64)
    {best : UInt64} (current : a.regs.r9 = best.toBitVec) :
    let b := s.layout
    let packet := b.record s.slots j
    ∃ t, Walk l.actualEntry (returnPC l) (recordTrace l.actualEntry b j (recordShape b.space packet)) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 35 ∧ t.mem = a.mem ∧
      t.regs.r9 = (recordMin b.space best packet).toBitVec ∧
      Kept a t frameTouched ∧ controlled a t := by
  let b := s.layout
  let packet := b.record s.slots j
  let base := l.actualEntry
  obtain ⟨m, wm, rm, pm, mm, gm, fm⟩ := recordLive h ready here mem row ptr
  cases live : (s.layout.record s.slots j).live
  · have endPC : m.rip = site base 35 := by simpa [packet, live, base] using pm
    refine ⟨m, ?_, rm, endPC, mm, ?_, ?_, fm⟩
    · simpa [recordTrace, recordShape, live, liveTrace, packet, b, base] using wm
    · simpa [recordMin, live, packet, b, gm] using current
    · intro r _; rw [gm]
  · have live' : (s.layout.record s.slots j).live = true := live
    have at19 : m.rip = site base 19 := by simpa [packet, live, base] using pm
    obtain ⟨n, wn, rn, pn, mn, gn, fn⟩ :=
      recordSpace h rm at19 (mm.trans mem) row (gm ▸ ptr) live' (gm ▸ space)
    have ngr := gn.trans gm
    by_cases same : packet.space = b.space
    · have at21 : n.rip = site base 21 := by simpa [packet, b, base, same] using pn
      obtain ⟨o, wo, ro, po, mo, co, oo, ko, fo⟩ :=
        selectedRecord h rn at21 (mn.trans (mm.trans mem)) row (ngr ▸ ptr) live' same
      have ob : o.regs.r9 = best.toBitVec := (ko .r9 (by simp)).trans (ngr ▸ current)
      obtain ⟨t, wt, rt, pt, mt, val, kt, ft⟩ :=
        scanFrames h row live' same packet.frames List.drop_zero ro po
          (mo.trans (mn.trans (mm.trans mem))) co oo ob
      refine ⟨t, ?_, rt, pt, mt.trans (mo.trans (mn.trans mm)), ?_, ?_,
        controlledTrans fm (controlledTrans fn (controlledTrans fo ft))⟩
      · simpa [recordTrace, recordShape, live, same, liveTrace, spaceTrace, List.append_assoc,
          packet, b, base] using wm.append (wn.append (wo.append wt))
      · simpa [recordMin, live, same, packet, b] using val
      · exact keptCompose (by intro r _; rw [ngr])
          (keptCompose (keepMore ko (by simp [frameTouched])) kt)
    · have at35 : n.rip = site base 35 := by simpa [packet, b, base, same] using pn
      refine ⟨n, ?_, rn, at35, mn.trans mm, ?_, ?_, controlledTrans fm fn⟩
      · simpa [recordTrace, recordShape, live, same, liveTrace, spaceTrace, packet, b, base]
          using wm.append wn
      · simpa [recordMin, live, same, packet, b, ngr] using current
      · intro r _; rw [ngr]

end Quic.CryptoUnacked.X86_64

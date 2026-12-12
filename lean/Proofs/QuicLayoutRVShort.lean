import Proofs.QuicLayoutRVFetch

noncomputable section
namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.Put24.Contract

set_option maxRecDepth 1000000
set_option maxHeartbeats 30000000
set_option linter.unusedSimpArgs false

private def atOffset (c : Context) (i : Nat) : Address := c.pc + BitVec.ofNat 64 i

private def Ready (c : Context) (s : RAMMachine) (i : Nat) : Prop :=
  ProtectedFrame c.footprint c.entry s ∧ s.regs.get? .PC = some (atOffset c i)

private def addrAdd (c : Context) (i n : Nat) :
    atOffset c i + BitVec.ofNat 64 n = atOffset c (i+n) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem ld8_decode (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0085b283).run s = .ok (.LOAD (8, r 11, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, landing, ↓reduceIte]
  rfl

private theorem li32_decode (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02000313).run s = .ok (.ITYPE (32, r 0, r 6, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, landing, ↓reduceIte]
  rfl

private theorem branch_decode (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x1062eb63).run s = .ok (.BTYPE (278, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, landing, ↓reduceIte]
  rfl

private theorem li1_decode (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4505).run s = .ok (.C_LI (1, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, compressed, ↓reduceIte]
  rfl

private theorem ld0_decode (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0005b283).run s = .ok (.LOAD (0, r 11, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, landing, ↓reduceIte]
  rfl

private theorem li192_decode (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0c000313).run s = .ok (.ITYPE (192, r 0, r 6, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, landing, ↓reduceIte]
  rfl

private theorem branch_config_decode (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x1062e763).run s = .ok (.BTYPE (270, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, landing, ↓reduceIte]
  rfl

private theorem li6_decode (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4519).run s = .ok (.C_LI (6, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, compressed, ↓reduceIte]
  rfl

private theorem ret_decode (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg, compressed, ↓reduceIte]
  rfl

private theorem fetched_base {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {i : Nat} (ready : Ready entry.context s i) (site : i ∈ offsets)
    (word : BitVec 32) (baseWord : isRVC (imageHalf i) = false)
    (bytes : BitVec.append (imageHalf (i+2)) (imageHalf i) = word) (ins : instruction)
    (decode : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
      (encdec_backwards word).run s = .ok ins s) :
    fetchInstruction.run s = .ok (some (4, ins)) s := by
  have f := fetch_at h i site ready.1 ready.2
  simp only [baseWord, Bool.false_eq_true, if_false] at f
  change (fetch ()).run s = .ok (.F_Base (BitVec.append (imageHalf (i+2)) (imageHalf i))) s at f
  rw [bytes] at f
  have decoded := decode (landing_disabled_of_frame ready.1 h.misa h.supervisor h.machine h.privilege)
  simp only [fetchInstruction, run_bind, f, decoded, run_pure]

private theorem fetched_compressed {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {i : Nat} (ready : Ready entry.context s i) (site : i ∈ offsets)
    (word : BitVec 16) (short : isRVC (imageHalf i) = true)
    (bytes : imageHalf i = word) (ins : instruction)
    (decode : (currentlyEnabled .Ext_Zca).run s = .ok true s →
      (encdec_compressed_backwards word).run s = .ok ins s) :
    fetchInstruction.run s = .ok (some (2, ins)) s := by
  have f := fetch_at h i site ready.1 ready.2
  simp only [short, if_true] at f
  rw [bytes] at f
  have decoded := decode (zca_of_frame ready.1 h.misa)
  simp only [fetchInstruction, run_bind, f, decoded, run_pure]

private def advance (s : RAMMachine) (next : Address) : RAMMachine :=
  put (put s .nextPC next) .PC next

private def writeAdvance (s : RAMMachine) (next : Address) (reg : Register)
    (value : RegisterType reg) : RAMMachine := put (put (put s .nextPC next) reg value) .PC next

private theorem readyAdvance {c : Context} {s : RAMMachine} {i j : Nat}
    (ready : Ready c s i) : Ready c (advance s (atOffset c j)) j := by
  exact ⟨frame_trans ready.1 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))), read_put _ _ _⟩

private theorem readyWrite {c : Context} {s : RAMMachine} {i j : Nat}
    (ready : Ready c s i) (reg : Register) (value : RegisterType reg)
    (scratch : ScratchRegister reg) : Ready c (writeAdvance s (atOffset c j) reg value) j := by
  exact ⟨frame_trans ready.1 (frame_three_registers _ _ .nextPC _ (by simp [ScratchRegister])
    reg value scratch .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩

private theorem nextReg {s : RAMMachine} {reg : Register} (value : RegisterType reg)
    (neq : .nextPC ≠ reg) (next : Address) :
    (put (put s .nextPC next) reg value).regs.get? .nextPC = some next :=
  (read_put_other _ _ _ _ neq).trans (read_put _ _ _)

private theorem mappedNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem read_extent (c : Context) (i : Nat) :
    readWord (byteAt c c.extentPtr) i =
      (mappedBytes c.mapping (c.extentPtr + BitVec.ofNat 64 i) 8).toNat := by
  rw [readWord, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList]
  simp only [mappedBytes, mappedNat, BitVec.add_zero, Nat.reducePow]
  simp only [Vector.ofFn, Array.toList_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_zero, Fin.val_succ, byteAt, UInt8.toNat, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
  omega

private theorem load_word {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (frame : ProtectedFrame entry.context.footprint entry.context.entry s)
    (ptr : s.regs.get? .x11 = some entry.context.extentPtr)
    (imm : BitVec 12) (offset : Nat) (allowed : offset = 0 ∨ offset = 8)
    (offsetEq : sign_extend (m := 64) imm = BitVec.ofNat 64 offset) :
    (execute_LOAD imm (r 11) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5
        (mappedBytes entry.context.mapping (entry.context.extentPtr + BitVec.ofNat 64 offset) 8)) := by
  obtain ⟨scope, ram, unmasked⟩ := h.extentWord offset allowed
  obtain ⟨status, statusReg, mp⟩ := h.mstatus
  obtain ⟨mode, modeGrant⟩ := h.mode
  let addr := entry.context.extentPtr + BitVec.ofNat 64 offset
  have alignment : addr.toNat % 8 = 0 := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases allowed with o | o <;> rw [o] <;>
      simp [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, h.extentAligned]
  have source : (rX_bits (r 11)).run s = .ok entry.context.extentPtr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ ptr]
  have grant := registerWordRead (r 11) source
    (h.platform.transformLoad _ _ addr frame.1 unmasked) status mode
    ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans statusReg) mp
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.privilege)
    (h.platform.userMode _ _ mode frame.1 modeGrant)
    (h.platform.transport _ _ addr 8 _ frame.1 frame.2 scope ram) alignment
  have assertWidth : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, assertWidth, offsetEq]
  erw [grant]
  simp only [run_bind]
  erw [show extend_value false (mappedBytes entry.context.mapping addr 8) =
    mappedBytes entry.context.mapping addr 8 from BitVec.signExtend_eq _]
  rfl

private theorem li6 (s : RAMMachine) (imm : BitVec 12) :
    (execute_ITYPE imm (r 0) (r 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

private theorem li10 (s : RAMMachine) (imm : BitVec 12) :
    (execute_ITYPE imm (r 0) (r 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

private theorem compare (s : RAMMachine) (imm : BitVec 13) (pc a b : Address)
    (pcReg : s.regs.get? .PC = some pc)
    (aReg : s.regs.get? .x5 = some a) (bReg : s.regs.get? .x6 = some b)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1) :
    (execute_BTYPE imm (r 6) (r 5) .BLTU).run s =
      .ok (.Retire_Success ())
        (if a.toNat < b.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have readA : (rX_bits (r 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a aReg]
  have readB : (rX_bits (r 6)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 b bReg]
  simp only [execute_BTYPE, run_bind, readA, readB, run_pure]
  have cond : zopz0zI_u a b = decide (a.toNat < b.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  rw [cond]
  by_cases taken : a.toNat < b.toNat
  · simpa only [taken, decide_true, if_true, run_bind, run_read s .PC pc pcReg] using
      permit_jump s (pc + sign_extend (m := 64) imm) aligned compressed
  · simp only [taken, decide_false, Bool.false_eq_true, if_false, run_pure]
    rfl

theorem small_execution {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (small : (key entry.context).outputExtent < resultSize) :
    ∃ trace t, Fetched entry.machine trace t ∧ trace.length = 5 ∧
      t.mem = entry.machine.mem ∧ t.regs.get? .x10 = some 1 ∧
      t.regs.get? .PC = some (load.actualCall + 4) := by
  let c := entry.context
  let s := c.entry
  let value := mappedBytes c.mapping (c.extentPtr + 8#64) 8
  let a := writeAdvance s (atOffset c 4) .x5 value
  let b := writeAdvance a (atOffset c 8) .x6 32
  let d := put (put (put b .nextPC (atOffset c 12)) .nextPC (atOffset c 286)) .PC (atOffset c 286)
  let e := writeAdvance d (atOffset c 288) .x10 1
  let t := put (put (put e .nextPC (atOffset c 290)) .nextPC c.continuation) .PC c.continuation
  let ld : instruction := .LOAD (8, r 11, r 5, false, 8)
  let const : instruction := .ITYPE (32, r 0, r 6, .ADDI)
  let blt : instruction := .BTYPE (278, r 6, r 5, .BLTU)
  let ok : instruction := .C_LI (1, r 10)
  let ret : instruction := .C_JR (r 1)
  have sReady : Ready c s 0 := ⟨frame_refl _ _, by simpa [atOffset, c, s] using h.pc⟩
  have aReady : Ready c a 4 := readyWrite sReady _ _ (by simp [ScratchRegister])
  have bReady : Ready c b 8 := readyWrite aReady _ _ (by simp [ScratchRegister])
  have stageFrame : ProtectedFrame c.footprint s (put b .nextPC (atOffset c 12)) :=
    frame_trans bReady.1 (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have dReady : Ready c d 286 :=
    ⟨frame_trans stageFrame (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister]))), read_put _ _ _⟩
  have eReady : Ready c e 288 := readyWrite dReady _ _ (by simp [ScratchRegister])
  have short : value.toNat < 32 := by
    have raw : readWord (byteAt c c.extentPtr) 8 < 32 := by
      simpa only [key, Registered.publicView, resultSize] using small
    simpa only [read_extent, value] using raw
  have f0 : fetchInstruction.run s = .ok (some (4, ld)) s :=
    fetched_base h sReady (by decide) _ (by decide) (by decide) _ (ld8_decode _)
  have f1 : fetchInstruction.run a = .ok (some (4, const)) a :=
    fetched_base h aReady (by decide) _ (by decide) (by decide) _ (li32_decode _)
  have f2 : fetchInstruction.run b = .ok (some (4, blt)) b :=
    fetched_base h bReady (by decide) _ (by decide) (by decide) _ (branch_decode _)
  have f3 : fetchInstruction.run d = .ok (some (2, ok)) d :=
    fetched_compressed h dReady (by decide) _ (by decide) (by decide) _ (li1_decode _)
  have f4 : fetchInstruction.run e = .ok (some (2, ret)) e :=
    fetched_compressed h eReady (by decide) _ (by decide) (by decide) _ (ret_decode _)
  have r0 : (retireDecoded executeSite 4 ld).run s = .ok true a := by
    apply retire_decoded _ _ _ (atOffset c 0) (atOffset c 4) sReady.2
    · rw [addrAdd]
      let staged := put s .nextPC (atOffset c 4)
      have frame : ProtectedFrame c.footprint s staged := frame_put _ _ _ _ (by simp [ScratchRegister])
      have ptr : staged.regs.get? .x11 = some c.extentPtr :=
        (read_put_other _ _ _ _ (by decide)).trans h.extentReg
      exact load_word h frame ptr 8 8 (Or.inr rfl) rfl
    · exact nextReg _ (by decide) _
  have r1 : (retireDecoded executeSite 4 const).run a = .ok true b := by
    apply retire_decoded _ _ _ (atOffset c 4) (atOffset c 8) aReady.2
    · rw [addrAdd]; exact li6 _ 32
    · exact nextReg _ (by decide) _
  have r2 : (retireDecoded executeSite 4 blt).run b = .ok true d := by
    apply retire_decoded _ _ _ (atOffset c 8) (atOffset c 286) bReady.2
    · rw [addrAdd]
      let staged := put b .nextPC (atOffset c 12)
      have pc : staged.regs.get? .PC = some (atOffset c 8) :=
        (read_put_other _ _ _ _ (by decide)).trans bReady.2
      have aReg : staged.regs.get? .x5 = some value := by
        simp [staged, b, a, writeAdvance, read_put, read_put_other]
      have bReg : staged.regs.get? .x6 = some 32#64 := by
        simp [staged, b, writeAdvance, read_put, read_put_other]
      have aligned : Sail.BitVec.access (atOffset c 8 + sign_extend (m := 64) (278 : BitVec 13)) 0 = 0#1 := by
        change Sail.BitVec.access (atOffset c 8 + BitVec.ofNat 64 278) 0 = 0#1
        rw [addrAdd]
        exact h.codeAligned 286 (by decide)
      change (execute_BTYPE 278 (r 6) (r 5) .BLTU).run staged = _
      rw [compare _ _ _ _ _ pc aReg bReg (zca_of_frame stageFrame h.misa) aligned]
      rw [if_pos (show value.toNat < (32#64).toNat from short)]
      change EStateM.Result.ok _ (put staged .nextPC (atOffset c 8 + BitVec.ofNat 64 278)) = _
      rw [addrAdd]
    · exact read_put _ _ _
  have r3 : (retireDecoded executeSite 2 ok).run d = .ok true e := by
    apply retire_decoded _ _ _ (atOffset c 286) (atOffset c 288) dReady.2
    · rw [addrAdd]; exact li10 _ 1
    · exact nextReg _ (by decide) _
  have r4 : (retireDecoded executeSite 2 ret).run e = .ok true t := by
    apply retire_decoded _ _ _ (atOffset c 288) c.continuation eReady.2
    · rw [addrAdd]
      let staged := put e .nextPC (atOffset c 290)
      have frame := frame_trans eReady.1 (frame_put _ _ .nextPC (atOffset c 290) (by simp [ScratchRegister]))
      have link : staged.regs.get? .x1 = some c.continuation :=
        (frame.1 .x1 (by simp [ScratchRegister])).symm.trans h.linkReg
      exact run_link_return _ _ _ link (read_put _ _ _) h.targetAligned
        (zca_of_frame frame h.misa)
        (landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege)
    · exact read_put _ _ _
  let trace := [observe s 4 ld, observe a 4 const, observe b 4 blt, observe d 2 ok, observe e 2 ret]
  refine ⟨trace, t, ?_, rfl, ?_, ?_, ?_⟩
  · rw [h.initial]
    exact Fetched.next f0 rfl r0 (Fetched.next f1 rfl r1 (Fetched.next f2 rfl r2
      (Fetched.next f3 rfl r3 (Fetched.ret f4 rfl r4))))
  · rw [h.initial]
    rfl
  · simp [t, e, writeAdvance, read_put, read_put_other]
  · exact (read_put _ _ _).trans (congrArg some h.link)

/-- With room for the result, a physically short config reaches the native
malformed return without touching configuration data. -/
theorem short_config_execution {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : resultSize ≤ (key entry.context).outputExtent)
    (small : (key entry.context).configExtent < configPrefix) :
    ∃ trace t, Fetched entry.machine trace t ∧ trace.length = 8 ∧
      t.mem = entry.machine.mem ∧ t.regs.get? .x10 = some 6 ∧
      t.regs.get? .PC = some (load.actualCall + 4) := by
  let c := entry.context
  let s := c.entry
  let value := mappedBytes c.mapping (c.extentPtr + 8#64) 8
  let capacity := mappedBytes c.mapping (c.extentPtr + 0#64) 8
  let a := writeAdvance s (atOffset c 4) .x5 value
  let b := writeAdvance a (atOffset c 8) .x6 32
  let d := advance b (atOffset c 12)
  let e := writeAdvance d (atOffset c 16) .x5 capacity
  let f := writeAdvance e (atOffset c 20) .x6 192
  let g := put (put (put f .nextPC (atOffset c 24)) .nextPC (atOffset c 290)) .PC (atOffset c 290)
  let j := writeAdvance g (atOffset c 292) .x10 6
  let t := put (put (put j .nextPC (atOffset c 294)) .nextPC c.continuation) .PC c.continuation
  let ld : instruction := .LOAD (8, r 11, r 5, false, 8)
  let const : instruction := .ITYPE (32, r 0, r 6, .ADDI)
  let blt : instruction := .BTYPE (278, r 6, r 5, .BLTU)
  let cfgLoad : instruction := .LOAD (0, r 11, r 5, false, 8)
  let cfgBound : instruction := .ITYPE (192, r 0, r 6, .ADDI)
  let cfgTest : instruction := .BTYPE (270, r 6, r 5, .BLTU)
  let err : instruction := .C_LI (6, r 10)
  let ret : instruction := .C_JR (r 1)
  have sReady : Ready c s 0 := ⟨frame_refl _ _, by simpa [atOffset, c, s] using h.pc⟩
  have aReady : Ready c a 4 := readyWrite sReady _ _ (by simp [ScratchRegister])
  have bReady : Ready c b 8 := readyWrite aReady _ _ (by simp [ScratchRegister])
  have dReady : Ready c d 12 := readyAdvance bReady
  have eReady : Ready c e 16 := readyWrite dReady _ _ (by simp [ScratchRegister])
  have fReady : Ready c f 20 := readyWrite eReady _ _ (by simp [ScratchRegister])
  have stageFrame : ProtectedFrame c.footprint s (put f .nextPC (atOffset c 24)) :=
    frame_trans fReady.1 (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have gReady : Ready c g 290 :=
    ⟨frame_trans stageFrame (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister]))), read_put _ _ _⟩
  have jReady : Ready c j 292 := readyWrite gReady _ _ (by simp [ScratchRegister])
  have enough : 32 ≤ value.toNat := by
    have raw : 32 ≤ readWord (byteAt c c.extentPtr) 8 := by
      simpa only [key, Registered.publicView, resultSize] using room
    simpa only [read_extent, value] using raw
  have short : capacity.toNat < 192 := by
    have raw : readWord (byteAt c c.extentPtr) 0 < 192 := by
      simpa only [key, Registered.publicView, configPrefix] using small
    have same := read_extent c 0
    rw [same] at raw
    exact raw
  have f0 : fetchInstruction.run s = .ok (some (4, ld)) s :=
    fetched_base h sReady (by decide) _ (by decide) (by decide) _ (ld8_decode _)
  have f1 : fetchInstruction.run a = .ok (some (4, const)) a :=
    fetched_base h aReady (by decide) _ (by decide) (by decide) _ (li32_decode _)
  have f2 : fetchInstruction.run b = .ok (some (4, blt)) b :=
    fetched_base h bReady (by decide) _ (by decide) (by decide) _ (branch_decode _)
  have f3 : fetchInstruction.run d = .ok (some (4, cfgLoad)) d :=
    fetched_base h dReady (by decide) _ (by decide) (by decide) _ (ld0_decode _)
  have f4 : fetchInstruction.run e = .ok (some (4, cfgBound)) e :=
    fetched_base h eReady (by decide) _ (by decide) (by decide) _ (li192_decode _)
  have f5 : fetchInstruction.run f = .ok (some (4, cfgTest)) f :=
    fetched_base h fReady (by decide) _ (by decide) (by decide) _ (branch_config_decode _)
  have f6 : fetchInstruction.run g = .ok (some (2, err)) g :=
    fetched_compressed h gReady (by decide) _ (by decide) (by decide) _ (li6_decode _)
  have f7 : fetchInstruction.run j = .ok (some (2, ret)) j :=
    fetched_compressed h jReady (by decide) _ (by decide) (by decide) _ (ret_decode _)
  have r0 : (retireDecoded executeSite 4 ld).run s = .ok true a := by
    apply retire_decoded _ _ _ (atOffset c 0) (atOffset c 4) sReady.2
    · rw [addrAdd]
      let staged := put s .nextPC (atOffset c 4)
      have frame : ProtectedFrame c.footprint s staged := frame_put _ _ _ _ (by simp [ScratchRegister])
      have ptr : staged.regs.get? .x11 = some c.extentPtr :=
        (read_put_other _ _ _ _ (by decide)).trans h.extentReg
      exact load_word h frame ptr 8 8 (Or.inr rfl) rfl
    · exact nextReg _ (by decide) _
  have r1 : (retireDecoded executeSite 4 const).run a = .ok true b := by
    apply retire_decoded _ _ _ (atOffset c 4) (atOffset c 8) aReady.2
    · rw [addrAdd]; exact li6 _ 32
    · exact nextReg _ (by decide) _
  have r2 : (retireDecoded executeSite 4 blt).run b = .ok true d := by
    apply retire_decoded _ _ _ (atOffset c 8) (atOffset c 12) bReady.2
    · rw [addrAdd]
      let staged := put b .nextPC (atOffset c 12)
      have pc : staged.regs.get? .PC = some (atOffset c 8) :=
        (read_put_other _ _ _ _ (by decide)).trans bReady.2
      have aReg : staged.regs.get? .x5 = some value := by
        simp [staged, b, a, writeAdvance, read_put, read_put_other]
      have bReg : staged.regs.get? .x6 = some 32#64 := by
        simp [staged, b, writeAdvance, read_put, read_put_other]
      have aligned : Sail.BitVec.access (atOffset c 8 + sign_extend (m := 64) (278 : BitVec 13)) 0 = 0#1 := by
        change Sail.BitVec.access (atOffset c 8 + BitVec.ofNat 64 278) 0 = 0#1
        rw [addrAdd]
        exact h.codeAligned 286 (by decide)
      change (execute_BTYPE 278 (r 6) (r 5) .BLTU).run staged = _
      rw [compare _ _ _ _ _ pc aReg bReg (zca_of_frame (frame_trans bReady.1 (frame_put _ _ _ _ (by simp [ScratchRegister]))) h.misa) aligned]
      rw [if_neg (show ¬ value.toNat < (32#64).toNat from Nat.not_lt.mpr enough)]
    · exact read_put _ _ _
  have r3 : (retireDecoded executeSite 4 cfgLoad).run d = .ok true e := by
    apply retire_decoded _ _ _ (atOffset c 12) (atOffset c 16) dReady.2
    · rw [addrAdd]
      let staged := put d .nextPC (atOffset c 16)
      have frame : ProtectedFrame c.footprint s staged :=
        frame_trans dReady.1 (frame_put _ _ _ _ (by simp [ScratchRegister]))
      have ptr : staged.regs.get? .x11 = some c.extentPtr :=
        (by simp [staged, d, b, a, advance, writeAdvance, read_put_other, s]; exact h.extentReg)
      exact load_word h frame ptr 0 0 (Or.inl rfl) rfl
    · exact nextReg _ (by decide) _
  have r4 : (retireDecoded executeSite 4 cfgBound).run e = .ok true f := by
    apply retire_decoded _ _ _ (atOffset c 16) (atOffset c 20) eReady.2
    · rw [addrAdd]; exact li6 _ 192
    · exact nextReg _ (by decide) _
  have r5 : (retireDecoded executeSite 4 cfgTest).run f = .ok true g := by
    apply retire_decoded _ _ _ (atOffset c 20) (atOffset c 290) fReady.2
    · rw [addrAdd]
      let staged := put f .nextPC (atOffset c 24)
      have pc : staged.regs.get? .PC = some (atOffset c 20) :=
        (read_put_other _ _ _ _ (by decide)).trans fReady.2
      have aReg : staged.regs.get? .x5 = some capacity := by
        simp [staged, f, e, writeAdvance, read_put, read_put_other]
      have bReg : staged.regs.get? .x6 = some 192#64 := by
        simp [staged, f, writeAdvance, read_put, read_put_other]
      have aligned : Sail.BitVec.access (atOffset c 20 + sign_extend (m := 64) (270 : BitVec 13)) 0 = 0#1 := by
        change Sail.BitVec.access (atOffset c 20 + BitVec.ofNat 64 270) 0 = 0#1
        rw [addrAdd]
        exact h.codeAligned 290 (by decide)
      change (execute_BTYPE 270 (r 6) (r 5) .BLTU).run staged = _
      rw [compare _ _ _ _ _ pc aReg bReg (zca_of_frame stageFrame h.misa) aligned]
      rw [if_pos (show capacity.toNat < (192#64).toNat from short)]
      change EStateM.Result.ok _ (put staged .nextPC (atOffset c 20 + BitVec.ofNat 64 270)) = _
      rw [addrAdd]
    · exact read_put _ _ _
  have r6 : (retireDecoded executeSite 2 err).run g = .ok true j := by
    apply retire_decoded _ _ _ (atOffset c 290) (atOffset c 292) gReady.2
    · rw [addrAdd]; exact li10 _ 6
    · exact nextReg _ (by decide) _
  have r7 : (retireDecoded executeSite 2 ret).run j = .ok true t := by
    apply retire_decoded _ _ _ (atOffset c 292) c.continuation jReady.2
    · rw [addrAdd]
      let staged := put j .nextPC (atOffset c 294)
      have frame := frame_trans jReady.1 (frame_put _ _ .nextPC (atOffset c 294) (by simp [ScratchRegister]))
      have link : staged.regs.get? .x1 = some c.continuation :=
        (frame.1 .x1 (by simp [ScratchRegister])).symm.trans h.linkReg
      exact run_link_return _ _ _ link (read_put _ _ _) h.targetAligned
        (zca_of_frame frame h.misa)
        (landing_disabled_of_frame frame h.misa h.supervisor h.machine h.privilege)
    · exact read_put _ _ _
  let trace := [observe s 4 ld, observe a 4 const, observe b 4 blt, observe d 4 cfgLoad,
    observe e 4 cfgBound, observe f 4 cfgTest, observe g 2 err, observe j 2 ret]
  refine ⟨trace, t, ?_, rfl, ?_, ?_, ?_⟩
  · rw [h.initial]
    exact Fetched.next f0 rfl r0 (Fetched.next f1 rfl r1 (Fetched.next f2 rfl r2
      (Fetched.next f3 rfl r3 (Fetched.next f4 rfl r4 (Fetched.next f5 rfl r5
        (Fetched.next f6 rfl r6 (Fetched.ret f7 rfl r7)))))))
  · rw [h.initial]
    rfl
  · simp [t, j, writeAdvance, read_put, read_put_other]
  · exact (read_put _ _ _).trans (congrArg some h.link)

end Quic.Layout.RISCV64

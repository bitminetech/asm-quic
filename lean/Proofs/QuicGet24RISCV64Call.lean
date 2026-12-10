import Models.QuicGet24RISCV64Call
import Proofs.QuicGet24RISCV64

noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Development-only site grants. These explicit intermediate premises are not
an independent entry contract or an equal statement. -/
structure SiteGrants (p : CallState) (output : BitVec 64) : Prop where
  pc : p.entry.regs.get? .PC = some p.pc
  fetch0 : (fetch ()).run p.entry = .ok (.F_Base 0x00054283) p.entry
  fetch1 : (fetch ()).run (call1 p) = .ok (.F_Base 0x00154303) (call1 p)
  fetch2 : (fetch ()).run (call2 p) = .ok (.F_Base 0x00254383) (call2 p)
  fetch3 : (fetch ()).run (call3 p) = .ok (.F_RVC 0x02c2) (call3 p)
  fetch4 : (fetch ()).run (call4 p) = .ok (.F_RVC 0x0322) (call4 p)
  fetch5 : (fetch ()).run (call5 p) = .ok (.F_Base 0x0062e2b3) (call5 p)
  fetch6 : (fetch ()).run (call6 p) = .ok (.F_Base 0x0072e2b3) (call6 p)
  fetch7 : (fetch ()).run (call7 p) = .ok (.F_Base 0x0055b023) (call7 p)
  fetch8 : (fetch ()).run (call8 p) = .ok (.F_RVC 0x4501) (call8 p)
  fetch9 : (fetch ()).run (call9 p) = .ok (.F_RVC 0x8082) (call9 p)
  landing0 : (currentlyEnabled .Ext_Zicfilp).run p.entry = .ok false p.entry
  landing1 : (currentlyEnabled .Ext_Zicfilp).run (call1 p) = .ok false (call1 p)
  landing2 : (currentlyEnabled .Ext_Zicfilp).run (call2 p) = .ok false (call2 p)
  landing5 : (currentlyEnabled .Ext_Zicfilp).run (call5 p) = .ok false (call5 p)
  landing6 : (currentlyEnabled .Ext_Zicfilp).run (call6 p) = .ok false (call6 p)
  landing7 : (currentlyEnabled .Ext_Zicfilp).run (call7 p) = .ok false (call7 p)
  compressed3 : (currentlyEnabled .Ext_Zca).run (call3 p) = .ok true (call3 p)
  compressed4 : (currentlyEnabled .Ext_Zca).run (call4 p) = .ok true (call4 p)
  compressed8 : (currentlyEnabled .Ext_Zca).run (call8 p) = .ok true (call8 p)
  compressed9 : (currentlyEnabled .Ext_Zca).run (call9 p) = .ok true (call9 p)
  stagedCompressed : (currentlyEnabled .Ext_Zca).run (put (call9 p) .nextPC (p.pc + 32)) =
    .ok true (put (call9 p) .nextPC (p.pc + 32))
  stagedLanding : (currentlyEnabled .Ext_Zicfilp).run (put (call9 p) .nextPC (p.pc + 32)) =
    .ok false (put (call9 p) .nextPC (p.pc + 32))
  read0 : (vmem_read (.Regidx 10) (sign_extend (m := 64) (0 : BitVec 12)) 1
    (.Load .Data) false false false).run (put p.entry .nextPC (p.pc + 4)) =
    .ok (.Ok p.a) (put p.entry .nextPC (p.pc + 4))
  read1 : (vmem_read (.Regidx 10) (sign_extend (m := 64) (1 : BitVec 12)) 1
    (.Load .Data) false false false).run (put (call1 p) .nextPC (p.pc + 8)) =
    .ok (.Ok p.b) (put (call1 p) .nextPC (p.pc + 8))
  read2 : (vmem_read (.Regidx 10) (sign_extend (m := 64) (2 : BitVec 12)) 1
    (.Load .Data) false false false).run (put (call2 p) .nextPC (p.pc + 12)) =
    .ok (.Ok p.c) (put (call2 p) .nextPC (p.pc + 12))
  outputReg : p.entry.regs.get? .x11 = some output
  aligned : output.toNat % 8 = 0
  ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite (put (call7 p) .nextPC (p.pc + 28)) output p.physical
  link : p.entry.regs.get? .x1 = some p.target
  targetAligned : Sail.BitVec.access p.target 0 = 0#1

private theorem bind_run {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem pure_run {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

/-- Compose the ten fetched retirements under explicit intermediate site grants. -/
theorem retire_call_scoped (p : CallState) (output : BitVec 64) (h : SiteGrants p output) :
    (retireSteps 10).run p.entry = .ok true (call10 p) := by
  have h0 : (retireFetched executeSite).run p.entry = .ok true (call1 p) := by
    simpa [call1, advance] using retire_load0 p.entry p.pc p.a h.pc h.fetch0 h.landing0 h.read0
  have h1 : (retireFetched executeSite).run (call1 p) = .ok true (call2 p) := by
    have pc : (call1 p).regs.get? .PC = some (p.pc + 4) := by
      simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
    simpa [call2, advance, BitVec.add_assoc] using
      retire_load1 (call1 p) (p.pc + 4) p.b pc h.fetch1 h.landing1 (by simpa [BitVec.add_assoc] using h.read1)
  have h2 : (retireFetched executeSite).run (call2 p) = .ok true (call3 p) := by
    have pc : (call2 p).regs.get? .PC = some (p.pc + 8) := by
      simp [call2, advance, put, Std.ExtDHashMap.get?_insert]
    simpa [call3, advance, BitVec.add_assoc] using
      retire_load2 (call2 p) (p.pc + 8) p.c pc h.fetch2 h.landing2 (by simpa [BitVec.add_assoc] using h.read2)
  have h3 : (retireFetched executeSite).run (call3 p) = .ok true (call4 p) := by
    have pc : (call3 p).regs.get? .PC = some (p.pc + 12) := by
      simp [call3, advance, put, Std.ExtDHashMap.get?_insert]
    have reg : (call3 p).regs.get? .x5 = some (p.a.zeroExtend 64) := by
      simp [call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
    simpa [call4, advance, BitVec.add_assoc] using
      retire_shift16 (call3 p) (p.pc + 12) (p.a.zeroExtend 64) pc reg h.fetch3 h.compressed3
  have h4 : (retireFetched executeSite).run (call4 p) = .ok true (call5 p) := by
    have pc : (call4 p).regs.get? .PC = some (p.pc + 14) := by
      simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
    have reg : (call4 p).regs.get? .x6 = some (p.b.zeroExtend 64) := by
      simp [call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
    simpa [call5, advance, BitVec.add_assoc] using
      retire_shift8 (call4 p) (p.pc + 14) (p.b.zeroExtend 64) pc reg h.fetch4 h.compressed4
  have h5 : (retireFetched executeSite).run (call5 p) = .ok true (call6 p) := by
    have pc : (call5 p).regs.get? .PC = some (p.pc + 16) := by
      simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
    have a : (call5 p).regs.get? .x5 = some (p.a.zeroExtend 64 <<< 16) := by
      simp [call5, call4, advance, put, Std.ExtDHashMap.get?_insert]
    have b : (call5 p).regs.get? .x6 = some (p.b.zeroExtend 64 <<< 8) := by
      simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
    simpa [call6, advance, BitVec.add_assoc] using
      retire_or6 (call5 p) (p.pc + 16) _ _ pc a b h.fetch5 h.landing5
  have h6 : (retireFetched executeSite).run (call6 p) = .ok true (call7 p) := by
    have pc : (call6 p).regs.get? .PC = some (p.pc + 20) := by
      simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
    have a : (call6 p).regs.get? .x5 = some ((p.a.zeroExtend 64 <<< 16) ||| (p.b.zeroExtend 64 <<< 8)) := by
      simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
    have c : (call6 p).regs.get? .x7 = some (p.c.zeroExtend 64) := by
      simp [call6, call5, call4, call3, advance, put, Std.ExtDHashMap.get?_insert]
    simpa [call7, value, advance, BitVec.add_assoc] using
      retire_or7 (call6 p) (p.pc + 20) _ _ pc a c h.fetch6 h.landing6
  have h7 : (retireFetched executeSite).run (call7 p) = .ok true (call8 p) := by
    have pc : (call7 p).regs.get? .PC = some (p.pc + 24) := by
      simp [call7, advance, put, Std.ExtDHashMap.get?_insert]
    have data : (call7 p).regs.get? .x5 = some (value p) := by
      simp [call7, advance, put, Std.ExtDHashMap.get?_insert]
    have out : (call7 p).regs.get? .x11 = some output := by
      simpa [call7, call6, call5, call4, call3, call2, call1, advance, put,
        Std.ExtDHashMap.get?_insert] using h.outputReg
    simpa [call8, BitVec.add_assoc] using retire_store64 (call7 p) (p.pc + 24) output p.physical
      (value p) pc h.fetch7 h.landing7 out data h.aligned (by simpa [BitVec.add_assoc] using h.ram)
  have h8 : (retireFetched executeSite).run (call8 p) = .ok true (call9 p) := by
    have pc : (call8 p).regs.get? .PC = some (p.pc + 28) := by
      simp [call8, put, Std.ExtDHashMap.get?_insert]
    simpa [call9, advance, BitVec.add_assoc] using retire_zero (call8 p) (p.pc + 28) pc h.fetch8 h.compressed8
  have h9 : (retireFetched executeSite).run (call9 p) = .ok true (call10 p) := by
    have pc : (call9 p).regs.get? .PC = some (p.pc + 30) := by
      simp [call9, advance, put, Std.ExtDHashMap.get?_insert]
    have link : (call9 p).regs.get? .x1 = some p.target := by
      simpa [call9, call8, call7, call6, call5, call4, call3, call2, call1, advance,
        Quic.RISCV64.WordRAM.patchWord, patchRAM, put,
        show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Std.ExtDHashMap.get?_insert] using h.link
    simpa [call10, BitVec.add_assoc] using retire_return (call9 p) (p.pc + 30) p.target pc link
      h.fetch9 h.compressed9 h.targetAligned (by simpa [BitVec.add_assoc] using h.stagedCompressed)
      (by simpa [BitVec.add_assoc] using h.stagedLanding)
  simp only [retireSteps, bind_run, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, pure_run]

/-- The completed call returns through the caller's link and reports success. -/
theorem call10_return_status (p : CallState) :
    (call10 p).regs.get? .PC = some p.target ∧ (call10 p).regs.get? .x10 = some 0 := by
  simp [call10, call9, advance, put, Std.ExtDHashMap.get?_insert]

/-- Scratch registers and the program counter are the only register changes. -/
theorem call10_register_frame (p : CallState) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (x5 : reg ≠ .x5)
    (x6 : reg ≠ .x6) (x7 : reg ≠ .x7) (x10 : reg ≠ .x10) :
    (call10 p).regs.get? reg = p.entry.regs.get? reg := by
  simp [call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance,
    Quic.RISCV64.WordRAM.patchWord, patchRAM, put,
    show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Std.ExtDHashMap.get?_insert,
    Ne.symm pc, Ne.symm next, Ne.symm x5, Ne.symm x6, Ne.symm x7, Ne.symm x10]

/-- The word store changes no physical byte outside the output footprint. -/
theorem call10_memory_frame (p : CallState) (index : Nat)
    (outside : ∀ i, i < 8 → index ≠ (p.physical + BitVec.ofNat 64 i).toNat) :
    (call10 p).mem[index]? = p.entry.mem[index]? := by
  have frame := Quic.RISCV64.WordRAM.patchWord_outside
    (put (call7 p) .nextPC (p.pc + 28)) p.physical (value p) index outside
  simpa [call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance, put] using frame

/-- Each physical output byte is the corresponding byte of the ETHLIB value. -/
theorem call10_output (p : CallState) (i : Nat) (hi : i < 8) :
    (call10 p).mem[(p.physical + BitVec.ofNat 64 i).toNat]? =
      some ((BitVec.ofNat 64 (Quic.Get24.reference (UInt8.ofBitVec p.a)
        (UInt8.ofBitVec p.b) (UInt8.ofBitVec p.c)) >>> (8 * i)).setWidth 8) := by
  have stored := Quic.RISCV64.WordRAM.patchWord_byte
    (put (call7 p) .nextPC (p.pc + 28)) p.physical (value p) i hi
  simpa [call10, call9, call8, advance, put, value, arithmetic_reference] using stored

end Quic.Get24.RISCV64

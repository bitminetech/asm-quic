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

/-- A successful register-only instruction preserves the platform frame. -/
theorem advance_frame (footprint : Nat → Prop) (s : RAMMachine) (pc : BitVec 64)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s pc reg v) := by
  unfold advance
  exact frame_trans (frame_trans
    (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_put footprint _ reg v scratch))
    (frame_put footprint _ .PC pc (by simp [ScratchRegister]))

/-- Every prefix preserves the protected translation/code/input footprint,
provided the entire physical output word is disjoint from that footprint. -/
theorem call_prefix_frames (p : CallState) (footprint : Nat → Prop)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat) :
    ProtectedFrame footprint p.entry (call1 p) ∧
    ProtectedFrame footprint p.entry (call2 p) ∧
    ProtectedFrame footprint p.entry (call3 p) ∧
    ProtectedFrame footprint p.entry (call4 p) ∧
    ProtectedFrame footprint p.entry (call5 p) ∧
    ProtectedFrame footprint p.entry (call6 p) ∧
    ProtectedFrame footprint p.entry (call7 p) ∧
    ProtectedFrame footprint p.entry (call8 p) ∧
    ProtectedFrame footprint p.entry (call9 p) ∧
    ProtectedFrame footprint p.entry (call10 p) := by
  have f1 : ProtectedFrame footprint p.entry (call1 p) := by
    exact advance_frame footprint _ _ .x5 _ (by simp [ScratchRegister])
  have f2 : ProtectedFrame footprint p.entry (call2 p) := by
    exact frame_trans f1 (advance_frame footprint (call1 p) _ .x6 _ (by simp [ScratchRegister]))
  have f3 : ProtectedFrame footprint p.entry (call3 p) := by
    exact frame_trans f2 (advance_frame footprint (call2 p) _ .x7 _ (by simp [ScratchRegister]))
  have f4 : ProtectedFrame footprint p.entry (call4 p) := by
    exact frame_trans f3 (advance_frame footprint (call3 p) _ .x5 _ (by simp [ScratchRegister]))
  have f5 : ProtectedFrame footprint p.entry (call5 p) := by
    exact frame_trans f4 (advance_frame footprint (call4 p) _ .x6 _ (by simp [ScratchRegister]))
  have f6 : ProtectedFrame footprint p.entry (call6 p) := by
    exact frame_trans f5 (advance_frame footprint (call5 p) _ .x5 _ (by simp [ScratchRegister]))
  have f7 : ProtectedFrame footprint p.entry (call7 p) := by
    exact frame_trans f6 (advance_frame footprint (call6 p) _ .x5 _ (by simp [ScratchRegister]))
  have f8 : ProtectedFrame footprint p.entry (call8 p) := by
    apply frame_trans f7
    unfold call8
    exact frame_trans (frame_trans
      (frame_put footprint (call7 p) .nextPC _ (by simp [ScratchRegister]))
      (Quic.RISCV64.WordRAM.frame_patchWord footprint _ _ _ separate))
      (frame_put footprint _ .PC _ (by simp [ScratchRegister]))
  have f9 : ProtectedFrame footprint p.entry (call9 p) := by
    exact frame_trans f8 (advance_frame footprint _ _ .x10 _ (by simp [ScratchRegister]))
  have f10 : ProtectedFrame footprint p.entry (call10 p) := by
    apply frame_trans f9
    unfold call10
    exact frame_trans (frame_trans
      (frame_put footprint (call9 p) .nextPC _ (by simp [ScratchRegister]))
      (frame_put footprint _ .nextPC _ (by simp [ScratchRegister])) )
      (frame_put footprint _ .PC _ (by simp [ScratchRegister]))
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩

/-- Every instruction site has the protected entry frame. -/
theorem frame_at_site (p : CallState) (footprint : Nat → Prop)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (site : RAMMachine)
    (member : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p]) :
    ProtectedFrame footprint p.entry site := by
  have frames := call_prefix_frames p footprint separate
  have frame : ProtectedFrame footprint p.entry site := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_refl footprint p.entry
    · exact frames.1
    · exact frames.2.1
    · exact frames.2.2.1
    · exact frames.2.2.2.1
    · exact frames.2.2.2.2.1
    · exact frames.2.2.2.2.2.1
    · exact frames.2.2.2.2.2.2.1
    · exact frames.2.2.2.2.2.2.2.1
    · exact frames.2.2.2.2.2.2.2.2.1
  exact frame

/-- An initial fetch grant transports to any of the ten execution sites. -/
theorem fetch_granules_at_site (p : CallState) (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (site : RAMMachine)
    (member : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p])
    (pc : Address) (half high : BitVec 16)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : FetchGranules mapping p.entry pc half high) :
    FetchGranules mapping site pc half high := by
  have frame := frame_at_site p footprint separate site member
  exact fetchGranules_of_frame platform frame pc half high wordScope lowScope upperScope grant

/-- A staged input read lease is derived from an entry lease. -/
theorem input_grant_at_site (p : CallState) (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (site : RAMMachine)
    (member : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p])
    (next address : Address) (inScope : scope address 1 (.Load .Data))
    (grant : OrdinaryRead mapping p.entry address 1 (.Load .Data)) :
    OrdinaryRead mapping (put site .nextPC next) address 1 (.Load .Data) := by
  have frame := frame_trans (frame_at_site p footprint separate site member)
    (frame_put footprint site .nextPC next (by simp [ScratchRegister]))
  exact platform.transport p.entry _ address 1 _ frame.1 frame.2 inScope grant

/-- The staged eight-byte output store lease is derived from the entry lease. -/
theorem word_grant_at_store (p : CallState) (footprint : Nat → Prop)
    (platform : Quic.RISCV64.WordRAM.StableWordRAM footprint)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (output : Address) (grant : Quic.RISCV64.WordRAM.OrdinaryWordWrite p.entry output p.physical) :
    Quic.RISCV64.WordRAM.OrdinaryWordWrite (put (call7 p) .nextPC (p.pc + 28)) output p.physical := by
  have frames := call_prefix_frames p footprint separate
  have frame := frame_trans frames.2.2.2.2.2.2.1
    (frame_put footprint (call7 p) .nextPC (p.pc + 28) (by simp [ScratchRegister]))
  exact platform.transport p.entry _ output p.physical frame grant

/-- The explicit RV64GC user profile consumed by the Sail extension checks. -/
structure UserProfile (s : RAMMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User

theorem profile_of_frame {s t : RAMMachine} {footprint : Nat → Prop}
    (frame : ProtectedFrame footprint s t) (profile : UserProfile s) : UserProfile t := by
  constructor
  · exact (frame.1 .misa (by simp [ScratchRegister])).symm.trans profile.misa
  · exact (frame.1 .senvcfg (by simp [ScratchRegister])).symm.trans profile.supervisor
  · exact (frame.1 .menvcfg (by simp [ScratchRegister])).symm.trans profile.machine
  · exact (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans profile.privilege

theorem extensions_of_profile (s : RAMMachine) (profile : UserProfile s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  exact ⟨zca_enabled s profile.misa, landing_pads_disabled s profile.privilege
    (user_landing_disabled s profile.misa profile.supervisor profile.machine)⟩

/-- Site feature checks follow from the entry profile and protected frame. -/
theorem extensions_at_site (p : CallState) (footprint : Nat → Prop)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (profile : UserProfile p.entry) (site : RAMMachine)
    (member : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p]) :
    (currentlyEnabled .Ext_Zca).run site = .ok true site ∧
    (currentlyEnabled .Ext_Zicfilp).run site = .ok false site :=
  extensions_of_profile site (profile_of_frame (frame_at_site p footprint separate site member) profile)

/-- The staged return feature checks follow from the same entry profile. -/
theorem extensions_at_staged_site (p : CallState) (footprint : Nat → Prop)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (profile : UserProfile p.entry) (site : RAMMachine)
    (member : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p]) (next : Address) :
    (currentlyEnabled .Ext_Zca).run (put site .nextPC next) = .ok true (put site .nextPC next) ∧
    (currentlyEnabled .Ext_Zicfilp).run (put site .nextPC next) = .ok false (put site .nextPC next) := by
  apply extensions_of_profile
  exact profile_of_frame (frame_trans (frame_at_site p footprint separate site member)
    (frame_put footprint site .nextPC next (by simp [ScratchRegister]))) profile

/-- Combine entry fetch grants, protected frames and the Sail fetch model. -/
theorem fetched_at_site (p : CallState) (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (profile : UserProfile p.entry) (site : RAMMachine)
    (member : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p])
    (pc : Address) (half high : BitVec 16)
    (atPC : site.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (wordScope : scope pc 4 (.InstructionFetch ()))
    (lowScope : scope pc 2 (.InstructionFetch ()))
    (upperScope : scope (pc + 2#64) 2 (.InstructionFetch ()))
    (grant : FetchGranules mapping p.entry pc half high) :
    (fetch ()).run site = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) site := by
  apply fetch_from_mapping pc half high atPC aligned
  · exact (extensions_at_site p footprint separate profile site member).1
  · exact fetch_granules_at_site p mapping footprint scope platform separate site member pc half high
      wordScope lowScope upperScope grant

/-- Initial executable-granule leases for the exact helper image. The last
high halfword is irrelevant when the final compressed fetch is unaligned. -/
structure ImageGrants (p : CallState) (mapping : LinuxMapping)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  aligned : ∀ i, i ∈ ([0,4,8,12,14,16,20,24,28,30] : List Nat) →
    Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  scopes : ∀ i, i ∈ ([0,4,8,12,14,16,20,24,28,30] : List Nat) →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2#64) 2 (.InstructionFetch ())
  grant0 : FetchGranules mapping p.entry (p.pc + 0#64) 0x4283 0x0005
  grant1 : FetchGranules mapping p.entry (p.pc + 4#64) 0x4303 0x0015
  grant2 : FetchGranules mapping p.entry (p.pc + 8#64) 0x4383 0x0025
  grant3 : FetchGranules mapping p.entry (p.pc + 12#64) 0x02c2 0x0322
  grant4 : FetchGranules mapping p.entry (p.pc + 14#64) 0x0322 0xe2b3
  grant5 : FetchGranules mapping p.entry (p.pc + 16#64) 0xe2b3 0x0062
  grant6 : FetchGranules mapping p.entry (p.pc + 20#64) 0xe2b3 0x0072
  grant7 : FetchGranules mapping p.entry (p.pc + 24#64) 0xb023 0x0055
  grant8 : FetchGranules mapping p.entry (p.pc + 28#64) 0x4501 0x8082
  grant9 : FetchGranules mapping p.entry (p.pc + 30#64) 0x8082 0x0000

/-- All ten instruction fetches follow from the entry image grants. -/
theorem fetched_exact_image (p : CallState) (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (profile : UserProfile p.entry) (atEntry : p.entry.regs.get? .PC = some p.pc)
    (image : ImageGrants p mapping scope) :
    (fetch ()).run p.entry = .ok (.F_Base 0x00054283) p.entry ∧
    (fetch ()).run (call1 p) = .ok (.F_Base 0x00154303) (call1 p) ∧
    (fetch ()).run (call2 p) = .ok (.F_Base 0x00254383) (call2 p) ∧
    (fetch ()).run (call3 p) = .ok (.F_RVC 0x02c2) (call3 p) ∧
    (fetch ()).run (call4 p) = .ok (.F_RVC 0x0322) (call4 p) ∧
    (fetch ()).run (call5 p) = .ok (.F_Base 0x0062e2b3) (call5 p) ∧
    (fetch ()).run (call6 p) = .ok (.F_Base 0x0072e2b3) (call6 p) ∧
    (fetch ()).run (call7 p) = .ok (.F_Base 0x0055b023) (call7 p) ∧
    (fetch ()).run (call8 p) = .ok (.F_RVC 0x4501) (call8 p) ∧
    (fetch ()).run (call9 p) = .ok (.F_RVC 0x8082) (call9 p) := by
  have f0 : (fetch ()).run p.entry = .ok (.F_Base 0x00054283) p.entry := by
    have sc := image.scopes 0 (by simp)
    have aligned := image.aligned 0 (by simp)
    have pc : p.entry.regs.get? .PC = some (p.pc + 0#64) := by simpa using atEntry
    have fetched := fetched_at_site p mapping footprint scope platform separate profile p.entry
      (by simp) (p.pc + 0#64) 0x4283 0x0005 pc aligned sc.1 sc.2.1 sc.2.2 image.grant0
    simpa [isRVC] using fetched
  have f1 : (fetch ()).run (call1 p) = .ok (.F_Base 0x00154303) (call1 p) := by
    have sc := image.scopes 4 (by simp)
    have aligned := image.aligned 4 (by simp)
    have pc : (call1 p).regs.get? .PC = some (p.pc + 4#64) := by
      simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call1 p)
      (by simp) (p.pc + 4#64) 0x4303 0x0015 pc aligned sc.1 sc.2.1 sc.2.2 image.grant1
    simpa [isRVC] using fetched
  have f2 : (fetch ()).run (call2 p) = .ok (.F_Base 0x00254383) (call2 p) := by
    have sc := image.scopes 8 (by simp)
    have aligned := image.aligned 8 (by simp)
    have pc : (call2 p).regs.get? .PC = some (p.pc + 8#64) := by
      simp [call2, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call2 p)
      (by simp) (p.pc + 8#64) 0x4383 0x0025 pc aligned sc.1 sc.2.1 sc.2.2 image.grant2
    simpa [isRVC] using fetched
  have f3 : (fetch ()).run (call3 p) = .ok (.F_RVC 0x02c2) (call3 p) := by
    have sc := image.scopes 12 (by simp)
    have aligned := image.aligned 12 (by simp)
    have pc : (call3 p).regs.get? .PC = some (p.pc + 12#64) := by
      simp [call3, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call3 p)
      (by simp) (p.pc + 12#64) 0x02c2 0x0322 pc aligned sc.1 sc.2.1 sc.2.2 image.grant3
    simpa [isRVC] using fetched
  have f4 : (fetch ()).run (call4 p) = .ok (.F_RVC 0x0322) (call4 p) := by
    have sc := image.scopes 14 (by simp)
    have aligned := image.aligned 14 (by simp)
    have pc : (call4 p).regs.get? .PC = some (p.pc + 14#64) := by
      simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call4 p)
      (by simp) (p.pc + 14#64) 0x0322 0xe2b3 pc aligned sc.1 sc.2.1 sc.2.2 image.grant4
    simpa [isRVC] using fetched
  have f5 : (fetch ()).run (call5 p) = .ok (.F_Base 0x0062e2b3) (call5 p) := by
    have sc := image.scopes 16 (by simp)
    have aligned := image.aligned 16 (by simp)
    have pc : (call5 p).regs.get? .PC = some (p.pc + 16#64) := by
      simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call5 p)
      (by simp) (p.pc + 16#64) 0xe2b3 0x0062 pc aligned sc.1 sc.2.1 sc.2.2 image.grant5
    simpa [isRVC] using fetched
  have f6 : (fetch ()).run (call6 p) = .ok (.F_Base 0x0072e2b3) (call6 p) := by
    have sc := image.scopes 20 (by simp)
    have aligned := image.aligned 20 (by simp)
    have pc : (call6 p).regs.get? .PC = some (p.pc + 20#64) := by
      simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call6 p)
      (by simp) (p.pc + 20#64) 0xe2b3 0x0072 pc aligned sc.1 sc.2.1 sc.2.2 image.grant6
    simpa [isRVC] using fetched
  have f7 : (fetch ()).run (call7 p) = .ok (.F_Base 0x0055b023) (call7 p) := by
    have sc := image.scopes 24 (by simp)
    have aligned := image.aligned 24 (by simp)
    have pc : (call7 p).regs.get? .PC = some (p.pc + 24#64) := by
      simp [call7, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call7 p)
      (by simp) (p.pc + 24#64) 0xb023 0x0055 pc aligned sc.1 sc.2.1 sc.2.2 image.grant7
    simpa [isRVC] using fetched
  have f8 : (fetch ()).run (call8 p) = .ok (.F_RVC 0x4501) (call8 p) := by
    have sc := image.scopes 28 (by simp)
    have aligned := image.aligned 28 (by simp)
    have pc : (call8 p).regs.get? .PC = some (p.pc + 28#64) := by
      simp [call8, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call8 p)
      (by simp) (p.pc + 28#64) 0x4501 0x8082 pc aligned sc.1 sc.2.1 sc.2.2 image.grant8
    simpa [isRVC] using fetched
  have f9 : (fetch ()).run (call9 p) = .ok (.F_RVC 0x8082) (call9 p) := by
    have sc := image.scopes 30 (by simp)
    have aligned := image.aligned 30 (by simp)
    have pc : (call9 p).regs.get? .PC = some (p.pc + 30#64) := by
      simp [call9, advance, put, Std.ExtDHashMap.get?_insert]
    have fetched := fetched_at_site p mapping footprint scope platform separate profile (call9 p)
      (by simp) (p.pc + 30#64) 0x8082 0x0000 pc aligned sc.1 sc.2.1 sc.2.2 image.grant9
    simpa [isRVC] using fetched
  exact ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩

/-- An input byte read at any of the first three staged load sites follows
from the entry read lease and shared stable-addressing platform contract. -/
theorem staged_input_read (p : CallState) (mapping : LinuxMapping)
    (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (profile : UserProfile p.entry) (input output : Address)
    (argInput : p.entry.regs.get? .x10 = some input)
    (write : Quic.RISCV64.WordRAM.OrdinaryWordWrite p.entry output p.physical)
    (site : RAMMachine) (member : site ∈ [p.entry, call1 p, call2 p])
    (next : Address) (imm : BitVec 12)
    (unmasked : (transform_effective_address
      (.Virtaddr (input + sign_extend (m := 64) imm)) (.Load .Data)).run p.entry =
      .ok (.Virtaddr (input + sign_extend (m := 64) imm)) p.entry)
    (inScope : scope (input + sign_extend (m := 64) imm) 1 (.Load .Data))
    (grant : OrdinaryRead mapping p.entry (input + sign_extend (m := 64) imm) 1 (.Load .Data)) :
    (vmem_read (.Regidx 10) (sign_extend (m := 64) imm) 1 (.Load .Data) false false false).run
      (put site .nextPC next) =
      .ok (.Ok (mappedBytes mapping (input + sign_extend (m := 64) imm) 1))
        (put site .nextPC next) := by
  let staged := put site .nextPC next
  have siteMember : site ∈ [p.entry, call1 p, call2 p, call3 p, call4 p,
      call5 p, call6 p, call7 p, call8 p, call9 p] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp
  have frame := frame_trans (frame_at_site p footprint separate site siteMember)
    (frame_put footprint site .nextPC next (by simp [ScratchRegister]))
  have sourceReg : staged.regs.get? .x10 = some input := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      simpa [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert] using argInput
  have source : (rX_bits (.Regidx 10)).run staged = .ok input staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x10 input sourceReg]
  obtain ⟨status, statusEntry, mp⟩ := write.mstatus
  obtain ⟨mode, modeEntry⟩ := write.translationMode
  have atStatus : staged.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans statusEntry
  have user : staged.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans profile.privilege
  have modeAt := platform.userMode p.entry staged mode frame.1 modeEntry
  have transform := platform.transformLoad p.entry staged _ frame.1 unmasked
  have ram := platform.transport p.entry staged _ 1 (.Load .Data) frame.1 frame.2 inScope grant
  exact input_byte_mapped staged mapping input status mode imm source transform atStatus mp user modeAt ram

/-- Development entry premises before the full independent baseline is fixed. -/
structure EntryGrants (p : CallState) (input output : Address) (mapping : LinuxMapping)
    (footprint : Nat → Prop) (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  entryPC : p.entry.regs.get? .PC = some p.pc
  inputReg : p.entry.regs.get? .x10 = some input
  outputReg : p.entry.regs.get? .x11 = some output
  linkReg : p.entry.regs.get? .x1 = some p.target
  outputAligned : output.toNat % 8 = 0
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  profile : UserProfile p.entry
  image : ImageGrants p mapping scope
  word : Quic.RISCV64.WordRAM.OrdinaryWordWrite p.entry output p.physical
  unmasked : ∀ i, i < 3 → (transform_effective_address
    (.Virtaddr (input + sign_extend (m := 64) (BitVec.ofNat 12 i))) (.Load .Data)).run p.entry =
      .ok (.Virtaddr (input + sign_extend (m := 64) (BitVec.ofNat 12 i))) p.entry
  readScope : ∀ i, i < 3 → scope (input + sign_extend (m := 64) (BitVec.ofNat 12 i)) 1 (.Load .Data)
  read : ∀ i, i < 3 → OrdinaryRead mapping p.entry (input + sign_extend (m := 64) (BitVec.ofNat 12 i)) 1 (.Load .Data)
  byte0 : p.a = mapping.byteAt input
  byte1 : p.b = mapping.byteAt (input + 1#64)
  byte2 : p.c = mapping.byteAt (input + 2#64)

/-- Discharge every development site grant from entry leases and platform transport. -/
theorem site_grants_from_entry (p : CallState) (input output : Address) (mapping : LinuxMapping)
    (footprint : Nat → Prop) (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (wordPlatform : Quic.RISCV64.WordRAM.StableWordRAM footprint)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (e : EntryGrants p input output mapping footprint scope) : SiteGrants p output := by
  have fs := fetched_exact_image p mapping footprint scope platform separate e.profile e.entryPC e.image
  have read0 : (vmem_read (.Regidx 10) (sign_extend (m := 64) (0 : BitVec 12)) 1
      (.Load .Data) false false false).run (put p.entry .nextPC (p.pc + 4)) =
      .ok (.Ok p.a) (put p.entry .nextPC (p.pc + 4)) := by
    have zero : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
    have h := staged_input_read p mapping footprint scope platform separate e.profile input output
      e.inputReg e.word p.entry (by simp) (p.pc + 4) (0 : BitVec 12)
      (e.unmasked 0 (by decide)) (e.readScope 0 (by decide))
      (e.read 0 (by decide))
    rw [zero] at h
    simpa [mappedBytes, e.byte0] using h
  have read1 : (vmem_read (.Regidx 10) (sign_extend (m := 64) (1 : BitVec 12)) 1
      (.Load .Data) false false false).run (put (call1 p) .nextPC (p.pc + 8)) =
      .ok (.Ok p.b) (put (call1 p) .nextPC (p.pc + 8)) := by
    have h := staged_input_read p mapping footprint scope platform separate e.profile input output
      e.inputReg e.word (call1 p) (by simp) (p.pc + 8) (1 : BitVec 12)
      (by simpa using e.unmasked 1 (by decide)) (by simpa using e.readScope 1 (by decide))
      (by simpa using e.read 1 (by decide))
    simpa [mappedBytes, e.byte1] using h
  have read2 : (vmem_read (.Regidx 10) (sign_extend (m := 64) (2 : BitVec 12)) 1
      (.Load .Data) false false false).run (put (call2 p) .nextPC (p.pc + 12)) =
      .ok (.Ok p.c) (put (call2 p) .nextPC (p.pc + 12)) := by
    have h := staged_input_read p mapping footprint scope platform separate e.profile input output
      e.inputReg e.word (call2 p) (by simp) (p.pc + 12) (2 : BitVec 12)
      (by simpa using e.unmasked 2 (by decide)) (by simpa using e.readScope 2 (by decide))
      (by simpa using e.read 2 (by decide))
    simpa [mappedBytes, e.byte2] using h
  refine {
    pc := e.entryPC, fetch0 := fs.1, fetch1 := fs.2.1, fetch2 := fs.2.2.1,
    fetch3 := fs.2.2.2.1, fetch4 := fs.2.2.2.2.1, fetch5 := fs.2.2.2.2.2.1,
    fetch6 := fs.2.2.2.2.2.2.1, fetch7 := fs.2.2.2.2.2.2.2.1,
    fetch8 := fs.2.2.2.2.2.2.2.2.1, fetch9 := fs.2.2.2.2.2.2.2.2.2,
    landing0 := ?_, landing1 := ?_, landing2 := ?_, landing5 := ?_, landing6 := ?_, landing7 := ?_,
    compressed3 := ?_, compressed4 := ?_, compressed8 := ?_, compressed9 := ?_,
    stagedCompressed := ?_, stagedLanding := ?_,
    read0 := read0, read1 := read1, read2 := read2, outputReg := e.outputReg,
    aligned := e.outputAligned, ram := word_grant_at_store p footprint wordPlatform separate output e.word,
    link := e.linkReg, targetAligned := e.targetAligned }
  · exact (extensions_at_site p footprint separate e.profile p.entry (by simp)).2
  · exact (extensions_at_site p footprint separate e.profile (call1 p) (by simp)).2
  · exact (extensions_at_site p footprint separate e.profile (call2 p) (by simp)).2
  · exact (extensions_at_site p footprint separate e.profile (call5 p) (by simp)).2
  · exact (extensions_at_site p footprint separate e.profile (call6 p) (by simp)).2
  · exact (extensions_at_site p footprint separate e.profile (call7 p) (by simp)).2
  · exact (extensions_at_site p footprint separate e.profile (call3 p) (by simp)).1
  · exact (extensions_at_site p footprint separate e.profile (call4 p) (by simp)).1
  · exact (extensions_at_site p footprint separate e.profile (call8 p) (by simp)).1
  · exact (extensions_at_site p footprint separate e.profile (call9 p) (by simp)).1
  · exact (extensions_at_staged_site p footprint separate e.profile (call9 p) (by simp) (p.pc + 32)).1
  · exact (extensions_at_staged_site p footprint separate e.profile (call9 p) (by simp) (p.pc + 32)).2

/-- Entry-to-return execution under the explicit development entry contract. -/
theorem retire_call_from_entry (p : CallState) (input output : Address) (mapping : LinuxMapping)
    (footprint : Nat → Prop) (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (platform : StableOrdinaryRAM mapping footprint scope)
    (wordPlatform : Quic.RISCV64.WordRAM.StableWordRAM footprint)
    (separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat)
    (entry : EntryGrants p input output mapping footprint scope) :
    (retireSteps 10).run p.entry = .ok true (call10 p) :=
  retire_call_scoped p output (site_grants_from_entry p input output mapping footprint scope
    platform wordPlatform separate entry)

end Quic.Get24.RISCV64

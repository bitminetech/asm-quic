import Proofs.QuicExpandLabelRISCV64Ready
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract.RISCV64 (Loaded)
local notation "expandRoutine" => Crypto.HKDFSHA256.RISCV64.expand
open Native (Match)
variable {c d : CPU}


open Crypto.ARM64.Imported (read8_of_cell)

theorem initializedAfter (h : RegistersAgree u d) : Native.Initialized u := by
  intro a hp hn sys
  cases a <;> try contradiction
  all_goals try exact False.elim (sys (by decide))
  case x1 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x1) = some (d.reg 1) := h.gprs 1
    exact ⟨d.reg 1,by simpa only [Option.map_id] using g⟩
  case x2 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x2) = some (d.reg 2) := h.gprs 2
    exact ⟨d.reg 2,by simpa only [Option.map_id] using g⟩
  case x3 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x3) = some (d.reg 3) := h.gprs 3
    exact ⟨d.reg 3,by simpa only [Option.map_id] using g⟩
  case x4 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x4) = some (d.reg 4) := h.gprs 4
    exact ⟨d.reg 4,by simpa only [Option.map_id] using g⟩
  case x5 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x5) = some (d.reg 5) := h.gprs 5
    exact ⟨d.reg 5,by simpa only [Option.map_id] using g⟩
  case x6 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x6) = some (d.reg 6) := h.gprs 6
    exact ⟨d.reg 6,by simpa only [Option.map_id] using g⟩
  case x7 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x7) = some (d.reg 7) := h.gprs 7
    exact ⟨d.reg 7,by simpa only [Option.map_id] using g⟩
  case x8 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x8) = some (d.reg 8) := h.gprs 8
    exact ⟨d.reg 8,by simpa only [Option.map_id] using g⟩
  case x9 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x9) = some (d.reg 9) := h.gprs 9
    exact ⟨d.reg 9,by simpa only [Option.map_id] using g⟩
  case x10 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x10) = some (d.reg 10) := h.gprs 10
    exact ⟨d.reg 10,by simpa only [Option.map_id] using g⟩
  case x11 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x11) = some (d.reg 11) := h.gprs 11
    exact ⟨d.reg 11,by simpa only [Option.map_id] using g⟩
  case x12 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x12) = some (d.reg 12) := h.gprs 12
    exact ⟨d.reg 12,by simpa only [Option.map_id] using g⟩
  case x13 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x13) = some (d.reg 13) := h.gprs 13
    exact ⟨d.reg 13,by simpa only [Option.map_id] using g⟩
  case x14 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x14) = some (d.reg 14) := h.gprs 14
    exact ⟨d.reg 14,by simpa only [Option.map_id] using g⟩
  case x15 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x15) = some (d.reg 15) := h.gprs 15
    exact ⟨d.reg 15,by simpa only [Option.map_id] using g⟩
  case x16 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x16) = some (d.reg 16) := h.gprs 16
    exact ⟨d.reg 16,by simpa only [Option.map_id] using g⟩
  case x17 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x17) = some (d.reg 17) := h.gprs 17
    exact ⟨d.reg 17,by simpa only [Option.map_id] using g⟩
  case x18 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x18) = some (d.reg 18) := h.gprs 18
    exact ⟨d.reg 18,by simpa only [Option.map_id] using g⟩
  case x19 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x19) = some (d.reg 19) := h.gprs 19
    exact ⟨d.reg 19,by simpa only [Option.map_id] using g⟩
  case x20 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x20) = some (d.reg 20) := h.gprs 20
    exact ⟨d.reg 20,by simpa only [Option.map_id] using g⟩
  case x21 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x21) = some (d.reg 21) := h.gprs 21
    exact ⟨d.reg 21,by simpa only [Option.map_id] using g⟩
  case x22 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x22) = some (d.reg 22) := h.gprs 22
    exact ⟨d.reg 22,by simpa only [Option.map_id] using g⟩
  case x23 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x23) = some (d.reg 23) := h.gprs 23
    exact ⟨d.reg 23,by simpa only [Option.map_id] using g⟩
  case x24 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x24) = some (d.reg 24) := h.gprs 24
    exact ⟨d.reg 24,by simpa only [Option.map_id] using g⟩
  case x25 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x25) = some (d.reg 25) := h.gprs 25
    exact ⟨d.reg 25,by simpa only [Option.map_id] using g⟩
  case x26 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x26) = some (d.reg 26) := h.gprs 26
    exact ⟨d.reg 26,by simpa only [Option.map_id] using g⟩
  case x27 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x27) = some (d.reg 27) := h.gprs 27
    exact ⟨d.reg 27,by simpa only [Option.map_id] using g⟩
  case x28 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x28) = some (d.reg 28) := h.gprs 28
    exact ⟨d.reg 28,by simpa only [Option.map_id] using g⟩
  case x29 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x29) = some (d.reg 29) := h.gprs 29
    exact ⟨d.reg 29,by simpa only [Option.map_id] using g⟩
  case x30 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x30) = some (d.reg 30) := h.gprs 30
    exact ⟨d.reg 30,by simpa only [Option.map_id] using g⟩
  case x31 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x31) = some (d.reg 31) := h.gprs 31
    exact ⟨d.reg 31,by simpa only [Option.map_id] using g⟩

theorem kept (before : RegistersAgree t c) (after : RegistersAgree u d)
    (stable : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → d.reg r = c.reg r) (f : Native.Resident t u) :
    Kept t u := by
  refine ⟨?_,f.tags,f.effects,f.cycles,f.choices,f.retains⟩
  intro a ha
  by_cases sys : IsSystemRegister a
  · exact f.system a sys
  have two : a = .x3 ∨ a = .x4 := by
    cases a <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (sys (by decide))
  rcases two with rfl|rfl
  · rw [Native.x3 after,Native.x3 before,stable 3 (.inl rfl)]
  · rw [Native.x4 after,Native.x4 before,stable 4 (.inr rfl)]

theorem survive (e : Entry p base s perm) (g : Entered p base s t)
    (before : Match (scope p base s t perm) t c) (after : Match (scope p base s t perm) u d)
    (eff : Effect (bottom s) c d (parameters p s)) : Slots p s u := by
  intro i hi
  refine Eq.trans ?_ (g.held.slots i hi)
  apply mapped_agrees
  intro j hj
  let a := slot s i + BitVec.ofNat 64 j
  have addr : a = atByte (bottom s) (928 + 8 * i + j) := by
    rw [← plus,stackSlot];rfl
  have value : a.toNat = (bottom s).toNat + (928 + 8 * i + j) := by
    rw [addr,(total e).index (by omega)]
  have away : OutOfScope (bottom s) 928 1040 a := by
    unfold OutOfScope within
    rw [(total e).index (by decide),(total e).index (by decide)]
    omega
  exact (after.mirror a).trans ((read8_of_cell _ (eff.frame a away)).trans (before.mirror a).symm)

theorem resume (e : Entry p base s perm) (g : Entered p base s t)
    {xs : List (List Access)}
    (r : Returned (scope p base s t perm) (bottom s) (cpu p base t perm) (parameters p s) t u xs d) :
    At p base s u 436 ∧ Held (infoPtr s) p s u := by
  have h := matched (perm:=perm) g
  have f := r.view
  have eff := r.effect
  have frame : Frame t u (writes p s) := ⟨kept h.regs f.regs r.fixed f.live.1,f.live.2⟩
  refine ⟨⟨f.regs.pc.trans (congrArg some (eff.pc.trans (reg1Eq g h))),frame_trans g.frame frame⟩,
    (Native.x2 f.regs).trans (congrArg some (eff.sp.trans (stackAt s))),
    ?_,?_,?_,?_,?_,?_,?_,?_,initializedAfter f.regs,survive e g h f eff⟩
  · have eq : d.reg 9 = (cpu p base t perm).reg 9 := eff.preserved ⟨2,by decide⟩
    exact (Native.x9 f.regs).trans ((congrArg some eq).trans ((Native.x9 h.regs).symm.trans g.held.secret))
  · have eq : d.reg 18 = (cpu p base t perm).reg 18 := eff.preserved ⟨3,by decide⟩
    exact (Native.x18 f.regs).trans ((congrArg some eq).trans ((Native.x18 h.regs).symm.trans g.held.label))
  · have eq : d.reg 19 = (cpu p base t perm).reg 19 := eff.preserved ⟨4,by decide⟩
    exact (Native.x19 f.regs).trans ((congrArg some eq).trans ((Native.x19 h.regs).symm.trans g.held.labelLen))
  · have eq : d.reg 20 = (cpu p base t perm).reg 20 := eff.preserved ⟨5,by decide⟩
    exact (Native.x20 f.regs).trans ((congrArg some eq).trans ((Native.x20 h.regs).symm.trans g.held.context))
  · have eq : d.reg 21 = (cpu p base t perm).reg 21 := eff.preserved ⟨6,by decide⟩
    exact (Native.x21 f.regs).trans ((congrArg some eq).trans ((Native.x21 h.regs).symm.trans g.held.contextLen))
  · have eq : d.reg 22 = (cpu p base t perm).reg 22 := eff.preserved ⟨7,by decide⟩
    exact (Native.x22 f.regs).trans ((congrArg some eq).trans ((Native.x22 h.regs).symm.trans g.held.length))
  · have eq : d.reg 23 = (cpu p base t perm).reg 23 := eff.preserved ⟨8,by decide⟩
    exact (Native.x23 f.regs).trans ((congrArg some eq).trans ((Native.x23 h.regs).symm.trans g.held.dst))
  · have eq : d.reg 24 = (cpu p base t perm).reg 24 := eff.preserved ⟨9,by decide⟩
    exact (Native.x24 f.regs).trans ((congrArg some eq).trans ((Native.x24 h.regs).symm.trans g.held.infoPtr))

end Quic.ExpandLabel.RISCV64

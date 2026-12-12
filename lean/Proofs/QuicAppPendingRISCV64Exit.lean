import Proofs.QuicAppPendingRISCV64Decode
import Proofs.RISCV64WordRAM
import Models.QuicAppPendingRISCV64Baseline

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev r : BitVec 5 → regidx := .Regidx

def staged (base : Address) (s : RAMMachine) (off : Nat) : RAMMachine :=
  put s .nextPC (address base off + (if isRVC (half off) then 2 else 4))

def advanced (base : Address) (after : RAMMachine) (off : Nat) : RAMMachine :=
  put after .PC (address base off + (if isRVC (half off) then 2 else 4))

structure SiteGrant (mapping : LinuxMapping) (s : RAMMachine) (base : Address) (off : Nat) : Prop where
  aligned : Sail.BitVec.access (address base off) 0 = 0#1
  fetched : FetchGranules mapping s (address base off) (half off) (half (off + 2))
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  multiply : (currentlyEnabled .Ext_M).run s = .ok true s
  zmmul : ∃ setting, (currentlyEnabled .Ext_Zmmul).run s = .ok setting s

def ambient (s : RAMMachine) : RAMMachine :=
  { s with regs := default, mem := default }

private theorem patchAmbient (s : RAMMachine) (a v : Address) :
    ambient (patchWord s a v) = ambient s := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, ih]
    rfl

/-- The native execution carries the invocation's borrowed read plan and its
frozen guest projection. -/
structure ReadPolicy where
  mapping : LinuxMapping
  permits : Address × Nat → Prop

instance : CoeFun ReadPolicy (fun _ => Address × Nat → Prop) := ⟨ReadPolicy.permits⟩

/-- Permission and translation facts for the current instruction's staged state. -/
structure ReadGrant (allow : ReadPolicy) (mapping : LinuxMapping) (s : RAMMachine)
    (addr : Address) (width : Nat) : Prop where
  ordinary : OrdinaryRead mapping s addr width (.Load .Data)
  aligned : addr.toNat % width = 0
  unmasked : (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s =
    .ok (.Virtaddr addr) s
  user : s.regs.get? .cur_privilege = some .User
  translation : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ (translationMode .User).run s = .ok mode s
  allowed : allow (addr, width)
  anchored : mapping = allow.mapping

structure ReadAt (allow : ReadPolicy) (base : Address) (off : Nat) (s : RAMMachine) : Prop where
  live : ∀ loc, (Quic.Expected.AppPending.RISCV64.observed base off s).read = some loc →
    ReadGrant allow allow.mapping (staged base s off) loc.1 loc.2

theorem readAtNone {allow : ReadPolicy} {base : Address} {off : Nat} {s : RAMMachine}
    (empty : (Quic.Expected.AppPending.RISCV64.observed base off s).read = none) :
    ReadAt allow base off s := by
  constructor
  intro loc seen
  rw [empty] at seen
  contradiction

theorem readAtLoad {allow : ReadPolicy} {base : Address} {off : Nat} {s : RAMMachine}
    {mapping : LinuxMapping} {imm : BitVec 12} {src dst : regidx} {unsigned : Bool} {width : Nat}
    {pointer : Address}
    (inst : expand (instructionAt off) = .LOAD (imm, src, dst, unsigned, width))
    (source : (rX_bits src).run s = .ok pointer s)
    (grant : ReadGrant allow mapping (staged base s off) (pointer + sign_extend (m := 64) imm) width) :
    ReadAt allow base off s := by
  constructor
  intro loc seen
  simp only [Quic.Expected.AppPending.RISCV64.observed, inst,
    Quic.Expected.AppPending.RISCV64.source, source] at seen
  cases Option.some.inj seen
  rw [← grant.anchored]
  exact grant

/-- Architectural facts needed to compare control and store retirements. -/
def FlowReady (base : Address) (off : Nat) (s q : RAMMachine) : Prop :=
  let stage := staged base s off
  match expand (instructionAt off) with
  | .BTYPE (imm, _, _, _) =>
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage ∧
    Sail.BitVec.access (address base off + sign_extend (m := 64) imm) 0 = 0#1
  | .JAL (imm, _) =>
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage ∧
    Sail.BitVec.access (address base off + sign_extend (m := 64) imm) 0 = 0#1
  | .JALR _ => q.regs.get? .PC = s.regs.get? .x1
  | .STORE _ =>
    q.regs.get? .PC = some (address base off + 4) ∧
    q.regs.get? .x1 = s.regs.get? .x1
  | _ => True

/-- The handoff from each decoded Sail handler to the native fetch/retire
proof. It records the live execution result before committing the next PC. -/
structure LocalRetirement (base : Address) (off : Nat) (s q : RAMMachine) : Prop where
  executed : ∃ after next, (executeSite (instructionAt off)).run (staged base s off) =
    .ok (.Retire_Success ()) after ∧ after.regs.get? .nextPC = some next ∧
    q = put after .PC next
  flow : FlowReady base off s q
  linkKept : q.regs.get? .x1 = s.regs.get? .x1

variable {allow : ReadPolicy}

inductive ExactSteps (allow : ReadPolicy) (base : Address) : Nat → RAMMachine → RAMMachine → Prop where
  | done (s : RAMMachine) : ExactSteps allow base 0 s s
  | next {s q t : RAMMachine} {n off : Nat} :
      off ∈ sites → s.regs.get? .PC = some (address base off) →
      (retireFetched executeSite).run s = .ok true q → ambient q = ambient s →
      q.regs.get? .x13 = s.regs.get? .x13 → ReadAt allow base off s →
      LocalRetirement base off s q → ExactSteps allow base n q t → ExactSteps allow base (n + 1) s t

theorem ExactSteps.append {base : Address} {a b : Nat} {s q t : RAMMachine}
    (first : ExactSteps allow base a s q) (last : ExactSteps allow base b q t) : ExactSteps allow base (a + b) s t := by
  induction first with
  | done => simpa using last
  | next site pc step quiet keepOutput read witness _ ih =>
    simpa only [Nat.succ_add] using ExactSteps.next site pc step quiet keepOutput read witness (ih last)

theorem ExactSteps.effects {base : Address} {n : Nat} {s t : RAMMachine}
    (steps : ExactSteps allow base n s t) : { t with regs := s.regs, mem := s.mem } = s := by
  have eq : ambient t = ambient s := by
    induction steps with
    | done => rfl
    | next _ _ _ quiet _ _ _ _ ih => exact ih.trans quiet
  exact congrArg (fun cpu : RAMMachine => {cpu with regs := s.regs, mem := s.mem}) eq

theorem linkAfterPut {r : Register} (distinct : r ≠ .x1) (s : RAMMachine)
    (value : RegisterType r) : (put s r value).regs.get? .x1 = s.regs.get? .x1 :=
  read_put_other _ _ _ _ (Ne.symm distinct)

theorem outputAfterPut {r : Register} (d : r ≠ .x13) (s : RAMMachine) (v : RegisterType r) :
    (put s r v).regs.get? .x13 = s.regs.get? .x13 :=
  read_put_other _ _ _ _ (Ne.symm d)

private theorem doRetire {s after : RAMMachine} {mapping : LinuxMapping} {base next : Address}
    {off : Nat} (site : off ∈ sites) (pc : s.regs.get? .PC = some (address base off))
    (grant : SiteGrant mapping s base off)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) after) (nextPC : after.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put after .PC next) := by
  obtain ⟨setting, zmmul⟩ := grant.zmmul
  exact retire_site site pc grant.aligned grant.fetched grant.compressed grant.landing
    grant.multiply zmmul effect nextPC

private theorem c_li (s : RAMMachine) :
    (executeSite (.C_LI (1, r 5))).run s = .ok (.Retire_Success ()) (put s .x5 1) := by
  rfl

private theorem c_li_zero (s : RAMMachine) :
    (executeSite (.C_LI (0, r 10))).run s = .ok (.Retire_Success ()) (put s .x10 0) := by
  rfl

private theorem c_return (s : RAMMachine) (target next : Address)
    (link : s.regs.get? .x1 = some target) (sequential : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (executeSite (.C_JR (r 1))).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  change (execute_JALR 0 (r 1) (r 0)).run s = _
  exact run_link_return s target next link sequential aligned compressed landing

private theorem storeOutput (s : RAMMachine) (source : regidx) (output physical value : Address)
    (ptr : s.regs.get? .x13 = some output)
    (readValue : (rX_bits source).run s = .ok value s)
    (ram : OrdinaryWordWrite s output physical) (aligned : output.toNat % 8 = 0) :
    (executeSite (.STORE (0, source, r 13, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical value) := by
  have outRead : (rX_bits (r 13#5)).run s = .ok output s := by
    simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ ptr]
  have write := virtualWordWrite ram aligned value
  have access : (vmem_write (r 13#5) (sign_extend (m := 64) (0#12)) 8 (value.setWidth (8*8)) (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
    have zeroImm : sign_extend (m := 64) (0#12) = 0 := rfl
    have unmasked := ram.unmasked
    simp only [EStateM.run] at outRead unmasked write
    simp [vmem_write, get_transformed_data_addr, r, zeroImm, ext_data_get_addr, outRead, unmasked, write,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8*8) =
      value.setWidth (8*8) := by
    change (value.extractLsb' 0 64).setWidth 64 = value.setWidth 64
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  change (execute_STORE 0 source (r 13#5) 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, readValue]
  erw [low, access]
  rfl

def exitStart : Bool → Nat
  | true => 252
  | false => 262

private def storeSite : Bool → Nat
  | true => 254
  | false => 262

private def statusSite : Bool → Nat
  | true => 258
  | false => 266

private def returnSite : Bool → Nat
  | true => 260
  | false => 268

structure ExitPlatform (allow : ReadPolicy) (mapping : LinuxMapping) (footprint : Nat → Prop)
    (base : Address) (entry : RAMMachine) (output physical : Address) : Prop where
  fetch : ∀ s, ProtectedFrame footprint entry s → ∀ off, off ∈ sites → SiteGrant mapping s base off
  write : ∀ s, ProtectedFrame footprint entry s → OrdinaryWordWrite s output physical
  outside : ∀ i, i < 8 → ¬footprint (physical + BitVec.ofNat 64 i).toNat
  outputAligned : output.toNat % 8 = 0

private theorem stage_frame (footprint : Nat → Prop) (base : Address) (s : RAMMachine) (off : Nat) :
    ProtectedFrame footprint s (staged base s off) :=
  frame_put _ _ _ _ (by simp [ScratchRegister])

private theorem advance_frame (footprint : Nat → Prop) (base : Address) (s : RAMMachine) (off : Nat) :
    ProtectedFrame footprint s (advanced base s off) :=
  frame_put _ _ _ _ (by simp [ScratchRegister])

private theorem offset_add (base : Address) (off width : Nat) :
    address base off + BitVec.ofNat 64 width = address base (off + width) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem next_store (base : Address) (s : RAMMachine) :
    (advanced base (put (staged base s 252) .x5 1) 252).regs.get? .PC = some (address base 254) := by
  have addressEq : address base 252 + (if isRVC (half 252) then 2 else 4) =
      address base 254 := by
    rw [if_pos (by decide)]
    exact offset_add base 252 2
  rw [advanced, addressEq]
  exact read_put _ _ _

private theorem next_status (base : Address) (s : RAMMachine) (pending : Bool) :
    (advanced base s (storeSite pending)).regs.get? .PC = some (address base (statusSite pending)) := by
  have addressEq : address base (storeSite pending) + (if isRVC (half (storeSite pending)) then 2 else 4) =
      address base (statusSite pending) := by
    cases pending
    · rw [if_neg (by decide)]
      exact offset_add base 262 4
    · rw [if_neg (by decide)]
      exact offset_add base 254 4
  rw [advanced, addressEq]
  exact read_put _ _ _

private theorem next_return (base : Address) (s : RAMMachine) (pending : Bool) :
    (advanced base s (statusSite pending)).regs.get? .PC = some (address base (returnSite pending)) := by
  have addressEq : address base (statusSite pending) + (if isRVC (half (statusSite pending)) then 2 else 4) =
      address base (returnSite pending) := by
    cases pending
    · rw [if_pos (by decide)]
      exact offset_add base 266 2
    · rw [if_pos (by decide)]
      exact offset_add base 258 2
  rw [advanced, addressEq]
  exact read_put _ _ _

private theorem store_frame {mapping : LinuxMapping} {footprint : Nat → Prop} {base output physical : Address}
    {s q : RAMMachine} (platform : ExitPlatform allow mapping footprint base s output physical)
    (pending : Bool) (frame : ProtectedFrame footprint s q)
    (pc : q.regs.get? .PC = some (address base (storeSite pending)))
    (pointer : q.regs.get? .x13 = some output)
    (data : if pending then q.regs.get? .x5 = some 1 else True) :
    let off := storeSite pending
    let value : Address := if pending then 1 else 0
    let t := advanced base (patchWord (staged base q off) physical value) off
    ExactSteps allow base 1 q t ∧ ProtectedFrame footprint s t ∧
      t.regs.get? .PC = some (address base (statusSite pending)) ∧
      t.mem = (patchWord q physical value).mem := by
  intro off value t
  have framed := frame_trans frame (stage_frame footprint base q off)
  have allowed := platform.write _ framed
  have outputAt : (staged base q off).regs.get? .x13 = some output := by
    rwa [staged, read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)]
  have site : off ∈ sites := by cases pending <;> decide
  have fetch := platform.fetch q frame off site
  have effect : (executeSite (instructionAt off)).run (staged base q off) =
      .ok (.Retire_Success ()) (patchWord (staged base q off) physical value) := by
    cases pending
    · exact storeOutput _ (r 0) output physical 0 outputAt rfl allowed platform.outputAligned
    · have readFive : (staged base q off).regs.get? .x5 = some 1 := by
        rw [staged, read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)]
        exact data
      have src : (rX_bits (r 5)).run (staged base q off) = .ok 1 (staged base q off) := by
        simp [r, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ readFive]
      exact storeOutput _ (r 5) output physical 1 outputAt src allowed platform.outputAligned
  have saved : (patchWord (staged base q off) physical value).regs = (staged base q off).regs := by
    rfl
  have next : (patchWord (staged base q off) physical value).regs.get? .nextPC =
      some (address base off + (if isRVC (half off) then 2 else 4)) := by
    rw [saved]
    exact read_put _ _ _
  have keepOutput : t.regs.get? .x13 = q.regs.get? .x13 := by
    change (advanced base (patchWord (staged base q off) physical value) off).regs.get? .x13 = _
    rw [advanced, outputAfterPut (by decide), saved, staged, outputAfterPut (by decide)]
  have ran : ExactSteps allow base 1 q t := .next site pc (doRetire site pc fetch effect next)
    (patchAmbient (staged base q off) physical value) keepOutput (by apply readAtNone; cases pending <;> rfl)
    ⟨⟨_, _, effect, next, rfl⟩, by
      have nextWide : (if isRVC (half off) then 2 else 4 : Address) = 4 := by
        cases pending <;> decide
      have atPC : t.regs.get? .PC = some (address base off + 4) := by
        change (advanced base _ off).regs.get? .PC = _
        unfold advanced
        rw [nextWide]
        exact read_put _ _ _
      have atLink : t.regs.get? .x1 = q.regs.get? .x1 := by
        change (advanced base _ off).regs.get? .x1 = _
        rw [advanced, read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC), saved,
          staged, read_put_other _ _ _ _ (by decide : Register.x1 ≠ .nextPC)]
      cases pending <;> exact ⟨atPC, atLink⟩, by
      change (advanced base (patchWord (staged base q off) physical value) off).regs.get? .x1 = _
      rw [advanced, linkAfterPut (by decide), saved, staged, linkAfterPut (by decide)]⟩ (.done _)
  have retained := frame_trans framed (frame_patchWord footprint _ physical value platform.outside)
  exact ⟨ran, frame_trans retained (advance_frame footprint base _ off),
    next_status base _ pending, rfl⟩

theorem fetched_store {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base output physical : Address} {s q : RAMMachine}
    (platform : ExitPlatform allow mapping footprint base s output physical)
    (pending : Bool) (frame : ProtectedFrame footprint s q)
    (pc : q.regs.get? .PC = some (address base (exitStart pending)))
    (pointer : q.regs.get? .x13 = some output) :
    ∃ t, ExactSteps allow base (if pending then 2 else 1) q t ∧ ProtectedFrame footprint s t ∧
      t.regs.get? .PC = some (address base (statusSite pending)) ∧
      t.mem = (patchWord q physical (if pending then 1 else 0)).mem := by
  cases pending
  · obtain ⟨ran, framed, atStatus, mem⟩ := store_frame platform false frame pc pointer trivial
    exact ⟨_, ran, framed, atStatus, mem⟩
  · let stagedQ := staged base q 252
    let after := put stagedQ .x5 1
    let ready := advanced base after 252
    have site : 252 ∈ sites := by decide
    have grant := platform.fetch q frame 252 site
    have atNext : after.regs.get? .nextPC = some (address base 252 + 2) := by
      unfold after
      rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x5)]
      exact read_put _ _ _
    have first : ExactSteps allow base 1 q ready :=
      .next site pc (doRetire site pc grant (c_li stagedQ) atNext) rfl (by simp only [outputAfterPut (by decide : Register.PC ≠ .x13),
        outputAfterPut (by decide : Register.x5 ≠ .x13), stagedQ, staged, outputAfterPut (by decide : Register.nextPC ≠ .x13)]) (readAtNone rfl) ⟨⟨_, _, c_li stagedQ, atNext, rfl⟩, trivial, by
          simp only [ready, after, advanced, stagedQ, staged, linkAfterPut (by decide : Register.PC ≠ .x1),
            linkAfterPut (by decide : Register.x5 ≠ .x1), linkAfterPut (by decide : Register.nextPC ≠ .x1)]⟩ (.done _)
    have framed : ProtectedFrame footprint s ready := frame_trans
      (frame_trans (frame_trans frame (stage_frame footprint base q 252))
        (frame_put _ _ _ _ (by simp [ScratchRegister])))
      (advance_frame footprint base after 252)
    have readyPtr : ready.regs.get? .x13 = some output := by
      unfold ready advanced after stagedQ staged
      rwa [read_put_other _ _ _ _ (by decide : Register.x13 ≠ .PC),
        read_put_other _ _ _ _ (by decide : Register.x13 ≠ .x5),
        read_put_other _ _ _ _ (by decide : Register.x13 ≠ .nextPC)]
    have readyData : ready.regs.get? .x5 = some 1 := by
      unfold ready advanced after
      rw [read_put_other _ _ _ _ (by decide : Register.x5 ≠ .PC)]
      exact read_put _ _ _
    obtain ⟨last, retained, atStatus, mem⟩ :=
      store_frame platform true framed (next_store base q) readyPtr readyData
    exact ⟨_, first.append last, retained, atStatus, mem⟩

theorem fetched_return {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base output physical target : Address} {s q : RAMMachine}
    (platform : ExitPlatform allow mapping footprint base s output physical)
    (pending : Bool) (frame : ProtectedFrame footprint s q)
    (pc : q.regs.get? .PC = some (address base (statusSite pending)))
    (link : s.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    ∃ t, ExactSteps allow base 2 q t ∧ ProtectedFrame footprint s t ∧
      t.regs.get? .PC = some target ∧ t.regs.get? .x10 = some 0 ∧ t.mem = q.mem := by
  let off := statusSite pending
  let after := put (staged base q off) .x10 0
  let ready := advanced base after off
  have site : off ∈ sites := by cases pending <;> decide
  have grant := platform.fetch q frame off site
  have atNext : after.regs.get? .nextPC =
      some (address base off + (if isRVC (half off) then 2 else 4)) := by
    unfold after
    rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)]
    exact read_put _ _ _
  have effect : (executeSite (instructionAt off)).run (staged base q off) =
      .ok (.Retire_Success ()) after := by
    cases pending <;> exact c_li_zero _
  have first : ExactSteps allow base 1 q ready := .next site pc (doRetire site pc grant effect atNext) rfl (by simp only [ready, after, advanced, staged,
    outputAfterPut (by decide : Register.PC ≠ .x13), outputAfterPut (by decide : Register.x10 ≠ .x13),
    outputAfterPut (by decide : Register.nextPC ≠ .x13)]) (readAtNone (by cases pending <;> rfl)) ⟨⟨_, _, effect, atNext, rfl⟩, by cases pending <;> trivial, by
      simp only [ready, after, advanced, staged, linkAfterPut (by decide : Register.PC ≠ .x1),
        linkAfterPut (by decide : Register.x10 ≠ .x1), linkAfterPut (by decide : Register.nextPC ≠ .x1)]⟩ (.done _)
  have retained : ProtectedFrame footprint s ready := frame_trans
    (frame_trans (frame_trans frame (stage_frame footprint base q off))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (advance_frame footprint base after off)
  let ret := returnSite pending
  let stagedR := staged base ready ret
  have retFrame := frame_trans retained (stage_frame footprint base ready ret)
  have retSite : ret ∈ sites := by cases pending <;> decide
  have retAtPC := next_return base after pending
  have retGrant := platform.fetch ready retained ret retSite
  have stageGrant := platform.fetch stagedR retFrame ret retSite
  have linkAt : stagedR.regs.get? .x1 = some target := by
    rw [← retFrame.1 .x1 (by simp [ScratchRegister])]
    exact link
  have sequential : stagedR.regs.get? .nextPC =
      some (address base ret + (if isRVC (half ret) then 2 else 4)) := read_put _ _ _
  let withTarget := put stagedR .nextPC target
  let t := put withTarget .PC target
  have retEffect : (executeSite (instructionAt ret)).run stagedR =
      .ok (.Retire_Success ()) withTarget := by
    cases pending <;> exact c_return _ _ _ linkAt sequential aligned stageGrant.compressed stageGrant.landing
  have last : ExactSteps allow base 1 ready t :=
    .next retSite retAtPC (doRetire retSite retAtPC retGrant retEffect (read_put _ _ _)) rfl (by simp only [withTarget, stagedR, staged,
      outputAfterPut (by decide : Register.PC ≠ .x13), outputAfterPut (by decide : Register.nextPC ≠ .x13)]) (readAtNone (by cases pending <;> rfl))
      ⟨⟨_, _, retEffect, read_put _ _ _, rfl⟩, by
        have originalLink : ready.regs.get? .x1 = some target := by
          simpa only [stagedR, staged, read_put_other _ _ _ _ (by decide : Register.x1 ≠ .nextPC)] using linkAt
        cases pending <;> exact (read_put _ _ _).trans originalLink.symm, by
          simp only [t, withTarget, stagedR, staged, linkAfterPut (by decide : Register.PC ≠ .x1),
            linkAfterPut (by decide : Register.nextPC ≠ .x1)]⟩ (.done _)
  have haveFrame : ProtectedFrame footprint s t := frame_trans
    (frame_trans retFrame (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have zeroStatus : t.regs.get? .x10 = some 0 := by
    unfold t withTarget stagedR staged ready advanced after
    rw [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)]
    exact read_put _ _ _
  exact ⟨t, first.append last, haveFrame, read_put _ _ _, zeroStatus, rfl⟩

/-- The two exits retire the linked store, clear the status, and return
through the original link register. The store is the only memory effect. -/
theorem fetched_exit {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base output physical target : Address} {s q : RAMMachine}
    (platform : ExitPlatform allow mapping footprint base s output physical)
    (pending : Bool) (frame : ProtectedFrame footprint s q)
    (pc : q.regs.get? .PC = some (address base (exitStart pending)))
    (pointer : q.regs.get? .x13 = some output)
    (link : s.regs.get? .x1 = some target)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    ∃ t, ExactSteps allow base (if pending then 4 else 3) q t ∧ ProtectedFrame footprint s t ∧
      t.regs.get? .PC = some target ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (patchWord q physical (if pending then 1 else 0)).mem := by
  obtain ⟨mid, stores, retained, status, stored⟩ := fetched_store platform pending frame pc pointer
  obtain ⟨fin, returns, saved, dst, result, unchanged⟩ :=
    fetched_return platform pending retained status link aligned
  have ran := stores.append returns
  have count : (if pending then 2 else 1) + 2 = (if pending then 4 else 3) := by
    cases pending <;> rfl
  exact ⟨fin, count ▸ ran, saved, dst, result, unchanged.trans stored⟩

end Quic.AppPending.RISCV64

#print axioms Quic.AppPending.RISCV64.fetched_exit

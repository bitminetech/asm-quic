import Models.QuicAppPendingRISCV64Decode
import Models.RISCV64WordRAM
import Expected.QuicAppPendingBaseline

noncomputable section
namespace Quic.Expected.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Expected.AppPending.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.AppPending.RISCV64 (half sites expand executeSite instructionAt)

structure Platform where
  physical : Address → Address
  readable : Address → Prop
  executable : Address → Prop
  footprint : Nat → Prop

structure Machine where
  platform : Platform
  cpu : RAMMachine

def bytes (s : Machine) : ByteMemory :=
  fun addr => (s.cpu.mem[(s.platform.physical addr).toNat]?).getD 0

def mapping (s : Machine) : LinuxMapping := ⟨bytes s, s.platform.executable, s.platform.readable⟩

def wordReg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] :
    RegisterType r := (s.regs.get? r).getD default

def source (r : regidx) (s : RAMMachine) : Address :=
  match (rX_bits r).run s with
  | .ok word _ => word
  | .error _ _ => 0

def observed (base : Address) (off : Nat) (s : RAMMachine) : Access :=
  let pc := address base off
  let width := if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (half off) then 4 else 2
  match expand (instructionAt off) with
  | .LOAD (imm, reg, _, _, size) =>
    ⟨pc, width, some (source reg s + sign_extend (m := 64) imm, size), none⟩
  | .STORE (imm, _, reg, size) =>
    ⟨pc, width, none, some (source reg s + sign_extend (m := 64) imm, size)⟩
  | _ => ⟨pc, width, none, none⟩

inductive Executes (base stop : Address) : List Access → RAMMachine → RAMMachine → Prop where
  | done (s : RAMMachine) (ret : s.regs.get? .PC = some stop) : Executes base stop [] s s
  | step {es : List Access} {s q t : RAMMachine} {off : Nat}
      (site : off ∈ sites) (pc : s.regs.get? .PC = some (address base off))
      (inside : address base off ≠ stop)
      (fetched : (retireFetched executeSite).run s = .ok true q)
      (rest : Executes base stop es q t) : Executes base stop (observed base off s :: es) s t

def key (l : Load .linuxRV) (a : Arguments) (slots : List Address) (s : Machine) : Public :=
  publicInputs l.actualEntry (returnPC l) (wordReg s.cpu .x2) a (bytes s) slots

def StableFrame (footprint : Nat → Prop) (s t : RAMMachine) : Prop :=
  (∀ r, ¬ScratchRegister r → r ≠ .x31 → s.regs.get? r = t.regs.get? r) ∧
  ∀ i, footprint i → s.mem[i]? = t.mem[i]?

structure DataGrant (m : LinuxMapping) (s : RAMMachine) (a : Address) (w : Nat) : Prop where
  ordinary : OrdinaryRead m s a w (.Load .Data)
  aligned : a.toNat % w = 0
  unmasked : (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  user : s.regs.get? .cur_privilege = some .User
  translation : ∃ status mode, s.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1 ∧ (translationMode .User).run s = .ok mode s

structure FetchGrant (m : LinuxMapping) (s : RAMMachine) (base : Address) (off : Nat) : Prop where
  aligned : Sail.BitVec.access (address base off) 0 = 0#1
  fetched : InitialFetchGranules m s (address base off) (half off) (half (off + 2))
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  multiply : (currentlyEnabled .Ext_M).run s = .ok true s
  zmmul : ∃ setting, (currentlyEnabled .Ext_Zmmul).run s = .ok setting s

structure Entry (l : Load .linuxRV) (a : Arguments) (slots : List Address) (s : Machine) : Prop where
  linked : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  pc : s.cpu.regs.get? .PC = some l.actualEntry
  arguments : s.cpu.regs.get? .x10 = some a.state ∧ s.cpu.regs.get? .x11 = some a.offset ∧
    s.cpu.regs.get? .x12 = some a.selector ∧ s.cpu.regs.get? .x13 = some a.output
  stackAligned : (wordReg s.cpu .x2).toNat % 16 = 0
  link : s.cpu.regs.get? .x1 = some (returnPC l)
  linkAligned : Sail.BitVec.access (returnPC l) 0 = 0#1
  linkExecutable : s.platform.executable (returnPC l)
  geometry : Geometry .linuxRV (key l a slots s)
  ownership : OwnedState (bytes s) (key l a slots s)
  image : ∀ i < Quic.AppPending.RISCV64.fetchImage.length,
    bytes s (address l.actualEntry i) = Quic.AppPending.RISCV64.fetchImage[i]!
  fetch : ∀ t, StableFrame s.platform.footprint s.cpu t → ∀ off ∈ sites,
    FetchGrant (mapping s) t l.actualEntry off
  read : ∀ t, StableFrame s.platform.footprint s.cpu t → ∀ loc ∈ readPlan .linuxRV (key l a slots s),
    DataGrant (mapping s) t loc.1 loc.2
  write : ∀ t, StableFrame s.platform.footprint s.cpu t →
    OrdinaryWordWrite t a.output (s.platform.physical a.output)
  contiguous : ∀ i < 8,
    s.platform.physical (address a.output i) = address (s.platform.physical a.output) i
  injectiveOutput : ∀ addr, ¬(addr - a.output).toNat < 8 →
    ∀ i < 8, s.platform.physical addr ≠ address (s.platform.physical a.output) i
  outputSeparate : ∀ i < 8, ¬s.platform.footprint (address (s.platform.physical a.output) i).toNat

def registered : Model .linuxRV where
  State := Machine
  image := Quic.AppPending.Linked.riscv64
  entry := Entry
  key := key
  run := fun l s es t => s.platform = t.platform ∧ Executes l.actualEntry (returnPC l) es s.cpu t.cpu
  bytes := bytes
  status := fun s => wordReg s.cpu .x10
  abi := fun l s t => t.cpu.regs.get? .PC = some (returnPC l) ∧ StableFrame s.platform.footprint s.cpu t.cpu
  permissions := fun s t => s.platform = t.platform
  effects := fun s t => {t.cpu with regs := s.cpu.regs, mem := s.cpu.mem} = s.cpu

end Quic.Expected.AppPending.RISCV64

import Models.RISCV64Resident
import Models.RISCV64WordRAM
import Expected.QuicOnVNContract

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

/-- The final two bytes come from the following linked instruction. -/
def bytes : List (BitVec 8) :=
  [0x10, 0x62, 0x49, 0xc2, 0x93, 0x72, 0x36, 0x00, 0x63, 0x9e, 0x02, 0x06,
   0x83, 0xb2, 0x05, 0x01, 0x63, 0x9a, 0x02, 0x06, 0x83, 0xb2, 0x85, 0x00,
   0x05, 0x43, 0x63, 0x95, 0x62, 0x06, 0xb4, 0x65, 0x93, 0xd2, 0xb6, 0x00,
   0x93, 0xf2, 0x32, 0x00, 0x63, 0x9e, 0x02, 0x04, 0x83, 0x42, 0x05, 0x00,
   0x03, 0x43, 0x15, 0x00, 0x83, 0x43, 0x25, 0x00, 0x03, 0x47, 0x35, 0x00,
   0xb3, 0xe2, 0x62, 0x00, 0xb3, 0xe2, 0x72, 0x00, 0x7d, 0x17, 0xb3, 0xe2,
   0xe2, 0x00, 0x63, 0x8d, 0x02, 0x02, 0x11, 0x05, 0x71, 0x16, 0x69, 0xfe,
   0x93, 0xe6, 0x46, 0x00, 0x93, 0xf6, 0xf6, 0xdf, 0xb4, 0xe5, 0x91, 0x42,
   0x23, 0xb4, 0x55, 0x00, 0x23, 0xb8, 0x05, 0x04, 0x9d, 0x42, 0x23, 0xbc,
   0x55, 0x04, 0x93, 0x85, 0x85, 0x7f, 0x23, 0xb0, 0x05, 0x10, 0xfd, 0x52,
   0x23, 0xb4, 0x55, 0x10, 0x23, 0xb4, 0x05, 0x12, 0x23, 0xb8, 0x55, 0x12,
   0x01, 0x45, 0x82, 0x80, 0x29, 0x71]

def offsets : List Nat :=
  [0,2,4,8,12,16,20,24,26,30,32,36,40,44,48,52,56,60,64,68,70,
   74,78,80,82,84,88,92,94,96,100,104,106,110,114,118,120,124,128,132,134]

def halfword (i : Nat) : BitVec 16 := bytes[i+1]! ++ bytes[i]!

def expand (i : instruction) : instruction :=
  let result := match i with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_BNEZ (imm, src) => execute_C_BNEZ imm src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs scalar => scalar
  | _ => i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, addr, size) => execute_STORE imm src addr size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .BTYPE (off, rhs, lhs, op) => execute_BTYPE off rhs lhs op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, ← encdec_compressed_backwards word)
  | .F_Base word => return some (4, ← encdec_backwards word)
  | _ => return none

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def observe (s : RAMMachine) (pc : Word) (off width : Nat) : Observation :=
  let extent := reg s .x12
  let conn := reg s .x11
  let versions := reg s .x10
  let f := Quic.Put24.Contract.Event.mk .fetch pc (if pc.toNat % 4 = 0 then 4 else width)
  match off with
  | 0 => ⟨f, some (extent, 8), none⟩
  | 12 => ⟨f, some (atOffset conn roleOffset, 8), none⟩
  | 20 => ⟨f, some (atOffset conn stateOffset, 8), none⟩
  | 30 => ⟨f, some (atOffset conn flagsOffset, 8), none⟩
  | 44 => ⟨f, some (versions, 1), none⟩
  | 48 => ⟨f, some (atOffset versions 1, 1), none⟩
  | 52 => ⟨f, some (atOffset versions 2, 1), none⟩
  | 56 => ⟨f, some (atOffset versions 3, 1), none⟩
  | 92 => ⟨f, none, some (atOffset conn flagsOffset, 8)⟩
  | 96 => ⟨f, none, some (atOffset conn stateOffset, 8)⟩
  | 100 => ⟨f, none, some (atOffset conn errorOffset, 8)⟩
  | 106 => ⟨f, none, some (atOffset conn reasonOffset, 8)⟩
  | 114 => ⟨f, none, some (atOffset conn 256, 8)⟩
  | 120 => ⟨f, none, some (atOffset conn 264, 8)⟩
  | 124 => ⟨f, none, some (atOffset conn 296, 8)⟩
  | 128 => ⟨f, none, some (atOffset conn 304, 8)⟩
  | _ => ⟨f, none, none⟩

structure State where
  cpu : RAMMachine
  physical : Word → Word
  executable : Word → Prop
  readable : Word → Prop
  footprint : Nat → Prop

def view (s : State) (live : RAMMachine) : LinuxMapping :=
  ⟨fun a => (live.mem[(s.physical a).toNat]?).getD 0, s.executable, s.readable⟩

def read (s : State) (a : Word) : Word := mappedBytes (view s s.cpu) a 8

def key (l : Load .linuxRV) (s : State) : Public :=
  let c := readConnection (read s) (reg s.cpu .x11)
  ⟨l.actualEntry, returnAddress l, reg s.cpu .x10, reg s.cpu .x11, reg s.cpu .x12, reg s.cpu .x2,
    wireBytes (UInt8.ofBitVec ∘ (view s s.cpu).byteAt) (reg s.cpu .x10)
      (read s (reg s.cpu .x12)).toNat,
    c.role, c.state, c.flags &&& 6144⟩

def regPresent (s : RAMMachine) (r : Register) : Prop := (s.regs.get? r).isSome

def readScope (k : Public) (a : Word) (width : Nat) : Prop :=
  (width = 8 ∧ (a = k.extent ∨ ∃ i ∈ [roleOffset,stateOffset,flagsOffset], a = atOffset k.conn i)) ∨
  (width = 1 ∧ (versionsRegion k).Contains a)

/-- The ordinary RAM grants are rooted in the initial invocation. Stores preserve
the protected physical footprint, including the linked fetch bytes. -/
structure Loaded (l : Load .linuxRV) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry .linuxRV
  linkCall : l.linkedCall = linkedCall .linuxRV
  pc : s.cpu.regs.get? .PC = some l.actualEntry
  link : s.cpu.regs.get? .x1 = some (returnAddress l)
  align : l.actualEntry.toNat % 4 = 0
  returnAlign : (returnAddress l).toNat % 2 = 0
  returnExec : s.executable (returnAddress l)
  stackAlign : (reg s.cpu .x2).toNat % 16 = 0
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14], regPresent s.cpu r
  geometry : Geometry .linuxRV (key l s)
  loan : ∃ outside, Borrowed .linuxRV (key l s) outside
  code : ∀ i < bytes.length, (view s s.cpu).byteAt (atOffset l.actualEntry i) = bytes[i]! ∧
    s.footprint (s.physical (atOffset l.actualEntry i)).toNat
  misa : s.cpu.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.cpu.regs.get? .senvcfg = some 0
  menvcfg : s.cpu.regs.get? .menvcfg = some 0
  mstatus : ∃ bits : Word, s.cpu.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.cpu.regs.get? .cur_privilege = some .User
  mode : ∀ live, ControlsAgree s.cpu live →
    ∃ mode, (translationMode .User).run live = .ok mode live
  fetch : ∀ live, ResidentFrame s.footprint s.cpu live → ∀ i ∈ offsets,
    InitialFetchGranules (view s live) live (atOffset l.actualEntry i) (halfword i) (halfword (i+2))
  load : ∀ live, ResidentFrame s.footprint s.cpu live →
    ∀ a width, readScope (key l s) a width →
      OrdinaryRead (view s live) live a width (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run live = .ok (.Virtaddr a) live
  store : ∀ live, ResidentFrame s.footprint s.cpu live →
    ∀ i ∈ (fields (readConnection (read s) (key l s).conn)).map Prod.fst,
      let a := atOffset (key l s).conn i
      OrdinaryWordWrite live a (s.physical a)
  storeLayout : ∀ i ∈ (fields (readConnection (read s) (key l s).conn)).map Prod.fst,
    let a := atOffset (key l s).conn i
    ∀ j < 8, s.physical (atOffset a j) = atOffset (s.physical a) j ∧
      ¬ s.footprint (atOffset (s.physical a) j).toNat
  storeNoSynonym : ∀ i ∈ (fields (readConnection (read s) (key l s).conn)).map Prod.fst,
    let a := atOffset (key l s).conn i
    ∀ x, ¬ (Region.mk a 8).Contains x → ∀ j < 8,
      s.physical x ≠ atOffset (s.physical a) j

/-- A compressed or base instruction is fetched in the current Sail memory and retired
by its Sail handler. A split fetch is observed as one contiguous instruction span. -/
inductive Steps (entry resume : Word) : State → List Observation → State → Prop where
  | returned (s : State) : s.cpu.regs.get? .PC = some resume → Steps entry resume s [] s
  | step {s t : State} {off n : Nat} {i : instruction} {live : RAMMachine} {events : List Observation} :
      off ∈ offsets → s.cpu.regs.get? .PC = some (atOffset entry off) →
      atOffset entry off ≠ resume → fetchDecode.run s.cpu = .ok (some (n,i)) s.cpu →
      (retireFetched execute).run s.cpu = .ok true live →
      Steps entry resume {s with cpu := live} events t →
      Steps entry resume s (observe s.cpu (atOffset entry off) off n :: events) t

def applyWrites (s : State) (writes : List (Nat × Word)) : Std.ExtHashMap Nat (BitVec 8) :=
  (writes.foldl (fun m (i,w) => patchWord m (s.physical (atOffset (reg s.cpu .x11) i)) w) s.cpu).mem

def frame (s t : State) : Prop :=
  ControlsAgree s.cpu t.cpu ∧
    {t.cpu with regs := s.cpu.regs, mem := s.cpu.mem} = s.cpu ∧
    {t with cpu := s.cpu} = s

def machine : Machine .linuxRV where
  State := State
  Memory := Std.ExtHashMap Nat (BitVec 8)
  image := bytes.map UInt8.ofBitVec
  entry := Loaded
  key := key
  run := fun l => Steps l.actualEntry (returnAddress l)
  initialMemory := (·.cpu.mem)
  status := (reg ·.cpu .x10)
  returned := fun l s t => t.cpu.regs.get? .PC = some (returnAddress l) ∧ frame s t
  read := read
  applyWrites := applyWrites
  normalEvents := fun tr => ∀ e ∈ tr, e.fetch.kind = .fetch

def LinuxEqual : Prop := Baseline.Equal machine.Requirements

end Quic.OnVN.RISCV64

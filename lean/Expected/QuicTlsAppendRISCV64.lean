import Models.RISCV64Resident
import Models.RISCV64WordRAM
import Expected.QuicTlsAppendBaseline

noncomputable section
namespace Quic.TlsAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def bytes : List (BitVec 8) :=
  [0x83,0x32,0x05,0x00, 0x03,0x33,0x06,0x00, 0xb7,0x23,0x00,0x00, 0x93,0x83,0x03,0xd1,
   0x63,0xe0,0x53,0x04, 0xb3,0x83,0x53,0x40, 0x63,0xec,0x63,0x02, 0xb3,0x86,0x62,0x00,
   0x13,0x07,0x85,0x00, 0x33,0x07,0x57,0x00, 0x63,0x0e,0x03,0x00, 0x83,0xc7,0x05,0x00,
   0x23,0x00,0xf7,0x00, 0x93,0x85,0x15,0x00, 0x13,0x07,0x17,0x00, 0x13,0x03,0xf3,0xff,
   0xe3,0x16,0x03,0xfe, 0x23,0x30,0xd5,0x00, 0x13,0x05,0x00,0x00, 0x67,0x80,0x00,0x00,
   0x13,0x05,0x10,0x00, 0x67,0x80,0x00,0x00]

def offsets : List Nat := (List.range 22).map (4 * ·)
def halfword (i : Nat) : BitVec 16 := bytes[i+1]! ++ bytes[i]!

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def execute : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (off, rhs, lhs, op) => execute_BTYPE off rhs lhs op
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def observe (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  match inst with
  | .LOAD (imm, src, _, _, size) =>
    let a ← rX_bits src
    return ⟨pc, 4, some (a + sign_extend (m := 64) imm, size), none⟩
  | .STORE (imm, _, dst, size) =>
    let a ← rX_bits dst
    return ⟨pc, 4, none, some (a + sign_extend (m := 64) imm, size)⟩
  | _ => return ⟨pc, 4, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | none => return none
  | some inst =>
    let event ← observe inst
    if ← retireDecoded execute 4 inst then return some event else return none

inductive Steps (resume : Word) : RAMMachine → List Access → RAMMachine → Prop where
  | returned (s) : s.regs.get? .PC = some resume → Steps resume s [] s
  | step {s t u : RAMMachine} {event : Access} {rest : List Access} :
      s.regs.get? .PC ≠ some resume →
      fetchedStep.run s = .ok (some event) t →
      Steps resume t rest u →
      Steps resume s (event :: rest) u

structure Guest where
  machine : RAMMachine
  mapping : LinuxMapping
  physicalAt : Word → Word
  footprint : Nat → Prop
  extent : Nat
  outside : List (Region × Bool)

def liveByte (s : Guest) (m : RAMMachine) (a : Word) : Byte :=
  (m.mem[(s.physicalAt a).toNat]?).getD 0

def view (s : Guest) (m : RAMMachine) : LinuxMapping :=
  {s.mapping with byteAt := liveByte s m}

def read64 (s : Guest) (a : Word) : Word := mappedBytes (view s s.machine) a 8

def reg (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)] : RegisterType r :=
  (s.regs.get? r).getD default

def key (l : Load .linuxRV) (s : Guest) : Public :=
  let r := reg s.machine
  let state := r .x10
  let n := r .x12
  ⟨l.actualEntry, continuation l, state, r .x11, n, r .x2, s.extent,
    (read64 s state).toNat, (read64 s n).toNat, none, 0⟩

def ReadScope (k : Public) (a : Word) (width : Nat) : Prop :=
  (width = 8 ∧ (a = k.state ∨ a = k.length)) ∨
  (width = 1 ∧ (sourceRegion k).Contains a)

/-- Platform grants are scoped to the entry guest's live RAM and may be
reused only while its protected physical footprint and controls agree. -/
structure Loaded (l : Load .linuxRV) (s : Guest) : Prop where
  linkEntry : l.linkedEntry = linkedEntry .linuxRV
  linkCall : l.linkedCall ∈ linkedCalls .linuxRV
  pc : s.machine.regs.get? .PC = some l.actualEntry
  link : s.machine.regs.get? .x1 = some (continuation l)
  registers : ∀ r ∈ [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15],
    (s.machine.regs.get? r).isSome
  geometry : Geometry .linuxRV (key l s)
  borrowed : Borrowed .linuxRV (key l s) s.outside
  entryAligned : l.actualEntry.toNat % 4 = 0
  returnAligned : (continuation l).toNat % 2 = 0
  stackAligned : (reg s.machine .x2).toNat % 16 = 0
  returnExecutable : s.mapping.executable (continuation l)
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.machine.regs.get? .senvcfg = some 0
  menvcfg : s.machine.regs.get? .menvcfg = some 0
  user : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Word, s.machine.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∀ m, ControlsAgree s.machine m →
    ∃ mode, (translationMode .User).run m = .ok mode m
  code : ∀ i < bytes.length,
    liveByte s s.machine (atOffset l.actualEntry i) = bytes[i]! ∧
    s.footprint (s.physicalAt (atOffset l.actualEntry i)).toNat
  fetchGrant : ∀ m, ResidentFrame s.footprint s.machine m → ∀ i ∈ offsets,
    InitialFetchGranules (view s m) m (atOffset l.actualEntry i) (halfword i) (halfword (i+2))
  readGrant : ∀ m, ResidentFrame s.footprint s.machine m →
    ∀ a w, ReadScope (key l s) a w →
      OrdinaryRead (view s m) m a w (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  countGrant : ∀ m, ResidentFrame s.footprint s.machine m →
    OrdinaryWordWrite m (key l s).state (s.physicalAt (key l s).state)
  byteGrant : ∀ m, ResidentFrame s.footprint s.machine m →
    ∀ i < capacity, let a := atOffset (key l s).state (8 + i);
      OrdinaryByteWrite m a (s.physicalAt a)
  countContiguous : ∀ i < 8,
    s.physicalAt (atOffset (key l s).state i) = atOffset (s.physicalAt (key l s).state) i
  writeUnprotected : ∀ a, (stateRegion (key l s)).Contains a → ¬ s.footprint (s.physicalAt a).toNat
  noSynonym : ∀ a, (stateRegion (key l s)).Contains a → ∀ other,
    s.physicalAt a = s.physicalAt other → a = other

def frame (s t : Guest) : Prop :=
  ResidentFrame s.footprint s.machine t.machine ∧
  {t.machine with regs := s.machine.regs, mem := s.machine.mem} = s.machine ∧
  {t with machine := s.machine} = s

def machine : Model .linuxRV where
  State := Guest
  image := bytes.map UInt8.ofBitVec
  entry := Loaded
  key := key
  outside := Guest.outside
  run := fun l s es t => Steps (continuation l) s.machine es t.machine ∧ {t with machine := s.machine} = s
  byte := fun s => liveByte s s.machine
  word := read64
  status := fun s => reg s.machine .x10
  abi := fun l s t => t.machine.regs.get? .PC = some (continuation l) ∧ frame s t
  frame := frame
  ordinary := fun base e => e.width = 4 ∧ ∃ i ∈ offsets, e.pc = atOffset base i

def LinuxExpected : Prop := Baseline.Equal (requirements machine)

end Quic.TlsAppend.RISCV64

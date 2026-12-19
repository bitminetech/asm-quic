import Expected.QuicCidIsRISCV64
import Expected.QuicPut24Contract

noncomputable section
namespace Quic.CidIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract
open Quic.Equal (address)
abbrev Region := Quic.Baseline.Region
abbrev Event := Quic.Equal.Registered.Event

structure Public where
  entry : Address
  tailEntry : Address
  p : Address
  n : Address
  m : Address
  output : Address
  stack : Address
  resume : Address

def Public.q (k : Public) : Address := address k.m payloadOffset

def compares (k : Public) (mapping : LinuxMapping) : Prop :=
  mappedBytes mapping k.n 8 = mappedBytes mapping k.m 8 ∧
    (mappedBytes mapping k.n 8).toNat ≤ CidPut.wireLimit

instance (k : Public) (mapping : LinuxMapping) : Decidable (compares k mapping) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Public.equalKey (k : Public) (mapping : LinuxMapping) : Quic.Equal.Registered.Public :=
  ⟨k.tailEntry, k.p, k.q, k.n, k.output, k.stack, k.resume,
    (mappedBytes mapping k.n 8).toNat⟩

def scope (k : Public) (a : Address) (w : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => Quic.Equal.Registered.InsideAccess ⟨k.entry, 48⟩ a w
  | .Load .Data => w = 8 ∧ (a = k.n ∨ a = k.m)
  | _ => False

def linkedEntries : Address × Address := (0x51260, 0x4beb0)

structure Entry (load : Load .linuxRV) (k : Public) (mapping : LinuxMapping)
    (physicalAt : Address → Address) (footprint : Nat → Prop) (s : RAMMachine) : Prop where
  linked : load.linkedEntry = linkedEntries.1
  placed : k.entry = load.actualEntry
  placedTail : k.tailEntry = linkedEntries.2 + load.slide
  continuation : k.resume = load.actualCall + 4
  pc : s.regs.get? .PC = some k.entry
  first : s.regs.get? .x10 = some k.p
  count : s.regs.get? .x11 = some k.n
  extent : s.regs.get? .x12 = some k.m
  output : s.regs.get? .x13 = some k.output
  stack : s.regs.get? .x2 = some k.stack
  link : s.regs.get? .x1 = some k.resume
  codeValid : ((⟨k.entry, 48⟩ : Region)).Valid
  entryAligned : k.entry.toNat % 4 = 0
  nAligned : k.n.toNat % 8 = 0
  mAligned : k.m.toNat % 8 = 0
  code : ∀ site : Site, InitialFetchGranules mapping s (address k.entry site.off) site.lo site.hi
  readN : Equal.RISCV64.ReadGrant mapping s k.n 8
  readM : Equal.RISCV64.ReadGrant mapping s k.m 8
  stable : StableOrdinaryRAM s mapping footprint (scope k)
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  user : s.regs.get? .cur_privilege = some .User
  resumeEven : Sail.BitVec.access k.resume 0 = 0#1
  outputAligned : k.output.toNat % 8 = 0
  outputWrite : OrdinaryWordWrite s k.output (physicalAt k.output)
  stableWord : StableWordRAM s footprint
  physicalSeparate : ∀ i, i < 8 → ¬ footprint (address (physicalAt k.output) i).toNat
  tailRAM : compares k mapping →
    ∀ t, ProtectedFrame footprint s t →
      StableOrdinaryRAM t mapping footprint (Equal.RISCV64.scope (k.equalKey mapping)) ∧
      StableWordRAM t footprint
  equalGrant : compares k mapping →
    Equal.RISCV64.Grant (k.equalKey mapping) mapping physicalAt footprint s

def ownEvent (base : Address) (i : Site)
    (read write : Option (Address × Nat) := none) : Event :=
  ⟨address base i.off, 4, read, write⟩

def observe (i : Site) (pc : Address) (s : RAMMachine) : Option Event :=
  match i with
  | .readN => (s.regs.get? .x11).map fun p => ⟨pc, 4, some (p, 8), none⟩
  | .readM => (s.regs.get? .x12).map fun p => ⟨pc, 4, some (p, 8), none⟩
  | .store => (s.regs.get? .x13).map fun p => ⟨pc, 4, none, some (p, 8)⟩
  | _ => some ⟨pc, 4, none, none⟩

inductive OwnExecutes : RAMMachine → List Event → RAMMachine → Prop where
  | stop (s : RAMMachine) : OwnExecutes s [] s
  | next {s t u : RAMMachine} {es : List Event} {e : Event} {i : Site} {pc : Address}
      (atPC : s.regs.get? .PC = some pc)
      (fetched : Equal.RISCV64.fetchDecode.run s = .ok (some (4, i.instr)) s)
      (seen : observe i pc s = some e)
      (retired : Equal.RISCV64.fetchedStep.run s = .ok true t)
      (rest : OwnExecutes t es u) : OwnExecutes s (e :: es) u

inductive Invocation (callee : Address) : RAMMachine → List Event → RAMMachine → Prop where
  | direct {s t es} (steps : OwnExecutes s es t) : Invocation callee s es t
  | tail {s t u es ds}
      (steps : OwnExecutes s es t) (transfer : t.regs.get? .PC = some callee)
      (compared : Equal.RISCV64.Executes t ds u) : Invocation callee s (es ++ ds) u

def boundTrace (k : Public) (mapping : LinuxMapping) : List Event :=
  if mappedBytes mapping k.n 8 = mappedBytes mapping k.m 8 then
    [ownEvent k.entry .limit, ownEvent k.entry .guard]
  else []

def publicTrace (k : Public) (mapping : LinuxMapping) : List Event :=
  let pc := k.entry
  ([ownEvent pc .readN (some (k.n, 8)), ownEvent pc .readM (some (k.m, 8)), ownEvent pc .compare] ++
    boundTrace k mapping) ++
    if compares k mapping then
      ([.saveN, .moveQ, .moveN, .tail].map fun i => ownEvent pc i) ++
      Equal.RISCV64.traceAt (k.equalKey mapping)
    else [ownEvent pc .store none (some (k.output, 8)), ownEvent pc .status, ownEvent pc .finish]

def LinuxExpected : Prop :=
  ∀ load k mapping physicalAt footprint s, Entry load k mapping physicalAt footprint s →
    ∃ t, Invocation k.tailEntry s (publicTrace k mapping) t ∧
      t.regs.get? .PC = some k.resume ∧ t.regs.get? .x10 = some 0 ∧ ControlsAgree s t ∧
      Equal.RISCV64.sameAux s t ∧
      t.mem = (patchWord s (physicalAt k.output) (reference mapping.byteAt k.p k.m
        (mappedBytes mapping k.n 8).toNat (mappedBytes mapping k.m 8).toNat).2).mem ∧
      (publicTrace k mapping).length ≤ 9 * (mappedBytes mapping k.n 8).toNat + 19

end Quic.CidIs.RISCV64

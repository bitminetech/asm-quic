import Expected.QuicEqualRISCV64RAM
import Expected.QuicEqualBaseline

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Registered

def setPCs (s : RAMMachine) (pc : Address) : RAMMachine := put (put s .nextPC pc) .PC pc

def advanceReg (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r) : RAMMachine :=
  put (put (put s .nextPC pc) r v) .PC pc

def fetchWidth (pc : Address) (width : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then 4 else width

def observe (pc : Address) (width : Nat) (inst : instruction) (s : RAMMachine) : Option Registered.Event :=
  let fetch := fetchWidth pc width
  match inst with
  | .LOAD (imm, .Regidx r, _, _, bytes) =>
    let pointer := if r = 10 then s.regs.get? .x10 else
      if r = 11 then s.regs.get? .x11 else if r = 12 then s.regs.get? .x12 else none
    pointer.map fun a => ⟨pc, fetch, some (a + sign_extend (m := 64) imm, bytes), none⟩
  | .STORE (imm, _, .Regidx r, bytes) =>
    if r = 13 then (s.regs.get? .x13).map
      (fun a => ⟨pc, fetch, none, some (a + sign_extend (m := 64) imm, bytes)⟩) else none
  | _ => some ⟨pc, fetch, none, none⟩

inductive Executes : RAMMachine → List Registered.Event → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes s [] s
  | next {s t u : RAMMachine} {tail : List Registered.Event} {event : Registered.Event}
      {pc : Address} {width : Nat} {inst : instruction}
      (atPC : s.regs.get? .PC = some pc)
      (decoded : fetchDecode.run s = .ok (some (width, inst)) s)
      (seen : observe pc width inst s = some event)
      (retired : fetchedStep.run s = .ok true t)
      (rest : Executes t tail u) : Executes s (event :: tail) u

def atOffset (base : Address) (off width : Nat) (read write : Option (Address × Nat) := none) :
    Registered.Event :=
  let pc := address base off
  ⟨pc, fetchWidth pc width, read, write⟩

def entryTrace (k : Public) : List Registered.Event :=
  [atOffset k.entry 0 2 (some (k.countPointer, 8)), atOffset k.entry 2 2]

def iteration (base a b : Address) : List Registered.Event :=
  [atOffset base 4 2, atOffset base 6 4 (some (a, 1)), atOffset base 10 4 (some (b, 1)),
   atOffset base 14 4, atOffset base 18 2, atOffset base 20 2, atOffset base 22 2,
   atOffset base 24 2, atOffset base 26 2]

def conclusion (base output : Address) : List Registered.Event :=
  [atOffset base 4 2, atOffset base 28 4, atOffset base 32 2 none (some (output, 8)),
   atOffset base 34 2, atOffset base 36 2, atOffset base 38 2, atOffset base 40 2, atOffset base 42 2]

def loopTrace (base a b output : Address) : Nat → List Registered.Event
  | 0 => conclusion base output
  | n+1 => iteration base a b ++ loopTrace base (address a 1) (address b 1) output n

def traceAt (k : Public) : List Registered.Event :=
  entryTrace k ++ loopTrace k.entry k.a k.b k.output k.count

def scope (k : Public) (p : Address) (w : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => InsideAccess (code .linuxRV k) p w
  | .Load .Data => ∃ r ∈ dataReads .linuxRV k, InsideAccess r p w
  | _ => False

/-- Platform grants for ordinary RAM taken under stable translation. -/
structure Grant (k : Public) (mapping : LinuxMapping) (physicalAt : Address → Address)
    (footprint : Nat → Prop) (s : RAMMachine) : Prop where
  input : ∃ loans, Leases .linuxRV k loans
  stableRead : StableOrdinaryRAM s mapping footprint (scope k)
  stableWord : StableWordRAM s footprint
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  user : s.regs.get? .cur_privilege = some .User
  entryEven : k.entry.toNat % 4 = 0
  resumeEven : Sail.BitVec.access k.resume 0 = 0#1
  codeFetch : ∀ i ∈ sites, InitialFetchGranules mapping s (address k.entry i)
    (halfword i) (halfword (i+2))
  countRead : ReadGrant mapping s k.countPointer 8
  firstRead : ∀ i, i < k.count → ReadGrant mapping s (address k.a i) 1
  secondRead : ∀ i, i < k.count → ReadGrant mapping s (address k.b i) 1
  outputWrite : OrdinaryWordWrite s k.output (physicalAt k.output)
  separate : ∀ i, i < 8 → ¬ footprint (address (physicalAt k.output) i).toNat

structure Entry (k : Public) (mapping : LinuxMapping) (physicalAt : Address → Address)
    (footprint : Nat → Prop) (s : RAMMachine) : Prop where
  grant : Grant k mapping physicalAt footprint s
  count : (mappedBytes mapping k.countPointer 8).toNat = k.count
  pc : s.regs.get? .PC = some k.entry
  a : s.regs.get? .x10 = some k.a
  b : s.regs.get? .x11 = some k.b
  countPtr : s.regs.get? .x12 = some k.countPointer
  output : s.regs.get? .x13 = some k.output
  link : s.regs.get? .x1 = some k.resume
  stack : s.regs.get? .x2 = some k.stack

def EqualScratch (r : Register) : Prop :=
  r = .PC ∨ r = .nextPC ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16

def sameRegisters (s t : RAMMachine) : Prop :=
  ∀ r, ¬ EqualScratch r → s.regs.get? r = t.regs.get? r

def sameAux (s t : RAMMachine) : Prop :=
  s.choiceState = t.choiceState ∧ s.tags = t.tags ∧
    s.cycleCount = t.cycleCount ∧ s.sailOutput = t.sailOutput

def CallExpected : Prop :=
  ∀ k mapping physicalAt footprint s, Entry k mapping physicalAt footprint s →
    ∃ out, Executes s (traceAt k) out ∧ (traceAt k).length = 9*k.count + 10 ∧
      out.regs.get? .PC = some k.resume ∧ out.regs.get? .nextPC = some k.resume ∧
      out.regs.get? .x10 = some 0 ∧ out.regs.get? .x11 = some (address k.b k.count) ∧
      out.regs.get? .x12 = some 0 ∧ out.regs.get? .x14 = some 0 ∧
      out.regs.get? .x15 = some 0 ∧ out.regs.get? .x16 = some 0 ∧ sameRegisters s out ∧ sameAux s out ∧
      out.mem = (patchWord s (physicalAt k.output) (reference mapping.byteAt k.a k.b k.count).2).mem

end Quic.Equal.RISCV64

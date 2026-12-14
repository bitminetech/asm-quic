import Expected.QuicStreamHandleImages
import Expected.QuicHandleRV

noncomputable section

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def words : List (BitVec 32) :=
  [0xfe010113, 0x00113c23, 0x40a582b3, 0x00513023, 0x16000293, 0x00513423,
   0x00060713, 0x3a050593, 0x00810613, 0x00010693, 0xe99ff0ef, 0x01813083,
   0x02010113, 0x00008067]

def instruction : Nat → instruction
  | 0 => .ITYPE (-32, r 2, r 2, .ADDI)
  | 1 => .STORE (24, r 1, r 2, 8)
  | 2 => .RTYPE (r 10, r 11, r 5, .SUB)
  | 3 => .STORE (0, r 5, r 2, 8)
  | 4 => .ITYPE (352, r 0, r 5, .ADDI)
  | 5 => .STORE (8, r 5, r 2, 8)
  | 6 => .ITYPE (0, r 12, r 14, .ADDI)
  | 7 => .ITYPE (928, r 10, r 11, .ADDI)
  | 8 => .ITYPE (8, r 2, r 12, .ADDI)
  | 9 => .ITYPE (0, r 2, r 13, .ADDI)
  | 10 => .JAL (-360, r 1)
  | 11 => .LOAD (24, r 2, r 1, false, 8)
  | 12 => .ITYPE (32, r 2, r 2, .ADDI)
  | _ => .JALR (0, r 1, r 0)

def DecodeExpected : Prop :=
  ∀ (s : RAMMachine) (i : Fin 14),
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (encdec_backwards words[i.val]!).run s = .ok (instruction i) s

end Quic.StreamHandle.RISCV64

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 7000000
structure Call where
  initial : RAMMachine
  base : Address
  state : Address
  stream : Address
  output : Address
  stack : Address
  continuation : Address
  physical : Address → Address

def frame (c : Call) : Address := c.stack - 32

def site (c : Call) (i : Nat) : Address := c.base + BitVec.ofNat 64 (4 * i)

def retireDestination (c : Call) (i : Nat) : Address :=
  if i = 10 then c.base - 320 else site c (i + 1)

def effect (c : Call) (i : Nat) (s : RAMMachine) : RAMMachine :=
  match i with
  | 0 => put s .x2 (frame c)
  | 1 => patchWord s (c.physical (frame c + 24)) c.continuation
  | 2 => put s .x5 (c.stream - c.state)
  | 3 => patchWord s (c.physical (frame c)) (c.stream - c.state)
  | 4 => put s .x5 352
  | 5 => patchWord s (c.physical (frame c + 8)) 352
  | 6 => put s .x14 c.output
  | 7 => put s .x11 (c.state + 928)
  | 8 => put s .x12 (frame c + 8)
  | 9 => put s .x13 (frame c)
  | _ => put (put s .nextPC (c.base - 320)) .x1 (site c 10 + 4#64)

def stage (c : Call) : Nat → RAMMachine
  | 0 => c.initial
  | i + 1 => put (effect c i (put (stage c i) .nextPC (site c i + 4#64))) .PC (retireDestination c i)

def beforeEffect (c : Call) (i : Nat) : RAMMachine :=
  put (stage c i) .nextPC (site c i + 4#64)

def lowHalf (i : Nat) : BitVec 16 := words[i]!.extractLsb' 0 16
def highHalf (i : Nat) : BitVec 16 := words[i]!.extractLsb' 16 16

structure SetupEntry (c : Call) (mapping : LinuxMapping) : Prop where
  pc : c.initial.regs.get? .PC = some c.base
  state : c.initial.regs.get? .x10 = some c.state
  stream : c.initial.regs.get? .x11 = some c.stream
  output : c.initial.regs.get? .x12 = some c.output
  stack : c.initial.regs.get? .x2 = some c.stack
  continuation : c.initial.regs.get? .x1 = some c.continuation
  alignedStack : c.stack.toNat % 16 = 0
  limitStack : 32 ≤ c.stack.toNat
  codeGrant : ∀ i < 11, InitialFetchGranules mapping (stage c i) (site c i) (lowHalf i) (highHalf i)
  codeAligned : ∀ i < 11, Sail.BitVec.access (site c i) 0 = 0#1
  landingDisabled : ∀ i < 11, (currentlyEnabled .Ext_Zicfilp).run (stage c i) = .ok false (stage c i)
  compressedEnabled : ∀ i < 11, (currentlyEnabled .Ext_Zca).run (stage c i) = .ok true (stage c i)
  callAligned : Sail.BitVec.access (c.base - 320) 0 = 0#1
  callCompressed : (currentlyEnabled .Ext_Zca).run (beforeEffect c 10) = .ok true (beforeEffect c 10)
  linkStore : OrdinaryWordWrite (beforeEffect c 1) (frame c + 24) (c.physical (frame c + 24))
  slotStore : OrdinaryWordWrite (beforeEffect c 3) (frame c) (c.physical (frame c))
  strideStore : OrdinaryWordWrite (beforeEffect c 5) (frame c + 8) (c.physical (frame c + 8))

def SetupExpected : Prop :=
  ∀ c mapping, SetupEntry c mapping →
    (Quic.Handle.RISCV64.retireSteps 11).run c.initial = .ok true (stage c 11) ∧
    (stage c 11).regs.get? .PC = some (c.base - 320) ∧
    (stage c 11).regs.get? .x1 = some (site c 11) ∧
    (stage c 11).regs.get? .x2 = some (frame c) ∧
    (stage c 11).regs.get? .x10 = some c.state ∧
    (stage c 11).regs.get? .x11 = some (c.state + 928) ∧
    (stage c 11).regs.get? .x12 = some (frame c + 8) ∧
    (stage c 11).regs.get? .x13 = some (frame c) ∧
    (stage c 11).regs.get? .x14 = some c.output

end Quic.StreamHandle.RISCV64

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def finishEffect (c : Call) (i : Nat) (s : RAMMachine) : RAMMachine :=
  match i with
  | 0 => put s .x1 c.continuation
  | 1 => put s .x2 c.stack
  | _ => put s .nextPC c.continuation

def finishDestination (c : Call) (i : Nat) : Address :=
  if i = 2 then c.continuation else site c (12 + i)

def finishStage (c : Call) (nested : RAMMachine) : Nat → RAMMachine
  | 0 => nested
  | i + 1 => put (finishEffect c i (put (finishStage c nested i) .nextPC (site c (11 + i) + 4#64)))
      .PC (finishDestination c i)

def beforeFinishEffect (c : Call) (nested : RAMMachine) (i : Nat) : RAMMachine :=
  put (finishStage c nested i) .nextPC (site c (11 + i) + 4#64)

structure FinishEntry (c : Call) (nested : RAMMachine) (mapping : LinuxMapping) : Prop where
  pc : nested.regs.get? .PC = some (site c 11)
  stack : nested.regs.get? .x2 = some (frame c)
  status : nested.regs.get? .x10 = some 0
  alignedStack : c.stack.toNat % 16 = 0
  limitStack : 32 ≤ c.stack.toNat
  codeGrant : ∀ i < 3, InitialFetchGranules mapping (finishStage c nested i)
    (site c (11 + i)) (lowHalf (11 + i)) (highHalf (11 + i))
  codeAligned : ∀ i < 3, Sail.BitVec.access (site c (11 + i)) 0 = 0#1
  landingDisabled : ∀ i < 3, (currentlyEnabled .Ext_Zicfilp).run (finishStage c nested i) =
    .ok false (finishStage c nested i)
  compressedEnabled : ∀ i < 3, (currentlyEnabled .Ext_Zca).run (finishStage c nested i) =
    .ok true (finishStage c nested i)
  returnAligned : Sail.BitVec.access c.continuation 0 = 0#1
  returnLandingDisabled : (currentlyEnabled .Ext_Zicfilp).run (beforeFinishEffect c nested 2) =
    .ok false (beforeFinishEffect c nested 2)
  returnCompressedEnabled : (currentlyEnabled .Ext_Zca).run (beforeFinishEffect c nested 2) =
    .ok true (beforeFinishEffect c nested 2)
  linkRead : OrdinaryRead mapping (beforeFinishEffect c nested 0) (frame c + 24) 8 (.Load .Data)
  linkUnmasked : (transform_effective_address (.Virtaddr (frame c + 24)) (.Load .Data)).run
    (beforeFinishEffect c nested 0) = .ok (.Virtaddr (frame c + 24)) (beforeFinishEffect c nested 0)
  linkValue : mappedBytes mapping (frame c + 24) 8 = c.continuation
  mstatus : ∃ bits : Address, (beforeFinishEffect c nested 0).regs.get? .mstatus = some bits ∧
    _get_Mstatus_MPRV bits = 0#1
  user : (beforeFinishEffect c nested 0).regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (translationMode .User).run (beforeFinishEffect c nested 0) =
    .ok mode (beforeFinishEffect c nested 0)

def FinishExpected : Prop :=
  ∀ c nested mapping, FinishEntry c nested mapping →
    (Quic.Handle.RISCV64.retireSteps 3).run nested = .ok true (finishStage c nested 3) ∧
    (finishStage c nested 3).regs.get? .PC = some c.continuation ∧
    (finishStage c nested 3).regs.get? .x1 = some c.continuation ∧
    (finishStage c nested 3).regs.get? .x2 = some c.stack ∧
    (finishStage c nested 3).regs.get? .x10 = some 0 ∧
    (finishStage c nested 3).mem = nested.mem ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → r ≠ .x2 →
      (finishStage c nested 3).regs.get? r = nested.regs.get? r

def setupTrace (c : Call) : List Quic.Handle.Registered.TraceEvent :=
  (List.range 11).map fun i =>
    (site c i, none,
      if i = 1 then some (frame c + 24, 8) else if i = 3 then some (frame c, 8)
      else if i = 5 then some (frame c + 8, 8) else none)

def finishTrace (c : Call) : List Quic.Handle.Registered.TraceEvent :=
  [(site c 11, some (frame c + 24,8), none), (site c 12, none, none), (site c 13, none, none)]

def observedSetup (c : Call) : List Quic.Handle.Registered.TraceEvent :=
  (List.range 11).map fun i =>
    let sp := Quic.Handle.RISCV64.observedReg i c.initial .x2
    ((Quic.Handle.RISCV64.observedReg i c.initial .PC).getD 0, none,
      if i = 1 then sp.map (fun a => (a + 24,8)) else
      if i = 3 then sp.map (fun a => (a,8)) else
      if i = 5 then sp.map (fun a => (a + 8,8)) else none)

def observedFinish (_c : Call) (last : RAMMachine) : List Quic.Handle.Registered.TraceEvent :=
  (List.range 3).map fun i =>
    let sp := Quic.Handle.RISCV64.observedReg i last .x2
    ((Quic.Handle.RISCV64.observedReg i last .PC).getD 0,
      if i = 0 then sp.map (fun a => (a + 24,8)) else none, none)

end Quic.StreamHandle.RISCV64

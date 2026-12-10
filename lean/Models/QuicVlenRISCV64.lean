import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Vlen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Linked leaf bytes, including the compressed instructions. -/
def imageBytes : List (BitVec 8) :=
  [0x83,0x32,0x05,0x00,0x13,0x03,0x00,0x04,0x63,0xeb,0x62,0x00,0x11,0x63,0x63,0xea,
   0x62,0x00,0x37,0x03,0x00,0x40,0x63,0xe8,0x62,0x00,0xa1,0x42,0x31,0xa0,0x85,0x42,
   0x21,0xa0,0x89,0x42,0x11,0xa0,0x91,0x42,0x23,0xb0,0x55,0x00,0x01,0x45,0x82,0x80]

def sites : List Nat := [0,4,8,12,14,18,22,26,28,30,32,34,36,38,40,44,46]

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

/-- The Sail main loop expands a compressed instruction using one further
    call to the generated execute dispatcher. -/
def executeSite (instruction : instruction) : SailM ExecutionResult := do
  match ← execute instruction with
  | .ExecuteAs expanded => execute expanded
  | effect => pure effect

/-- Each PC is sampled from the actual machine before a successful fetched step. -/
def run : Nat → SailM (Option (List Address))
  | 0 => pure (some [])
  | n + 1 => do
      let pc ← get_arch_pc ()
      let retired ← retireFetched executeSite
      if retired then
        let rest ← run n
        pure (rest.map (pc :: ·))
      else pure none

end Quic.Vlen.RISCV64

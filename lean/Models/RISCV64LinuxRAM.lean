-- Adapted from asm-discv5 9ae6457308711f096d360a57705fbfb555f45f87.
-- Ordinary-RAM translation and permissions are explicit caller premises.
import Models.RISCV64Platform
import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import LeanRV64D.VmemUtils

noncomputable section

namespace Quic.RISCV64.LinuxRAM

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Address := BitVec 64

abbrev RAMMachine := SequentialState RegisterType trivialChoiceSource

def put (s : RAMMachine) (r : Register) (v : RegisterType r) : RAMMachine :=
  { s with regs := s.regs.insert r v }

/-- The OS/board boundary projects accessible virtual memory onto ordinary RAM. The projection
is a virtual byte view of this Linux task, not an identity physical mapping. It requires stable
page tables and access permissions, no memory-mapped I/O, and a normal successful access
without page-table or other architectural state mutation. For example, hardware reference bits
must already be installed, or their bookkeeping must be outside this projection. The pinned
Sail fetch and load functions consume this boundary below. -/
structure LinuxMapping where
  byteAt : Address → BitVec 8
  executable : Address → Prop
  readable : Address → Prop

/-- A little-endian read of a projected virtual-memory granule. -/
def mappedBytes (mapping : LinuxMapping) (a : Address) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | 1 => mapping.byteAt a
  | n + 2 => mappedBytes mapping (a + 1#64) (n + 1) ++ mapping.byteAt a

structure OrdinaryRead (mapping : LinuxMapping) (s : RAMMachine)
    (address : Address) (width : Nat) (access : MemoryAccessType mem_payload) : Prop where
  mapped : ∃ physical : BitVec 64,
    (translateAddr (.Virtaddr address) access).run s =
      .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s ∧
    (mem_read access .PBMT_PMA (.Physaddr physical) width false false false).run s =
      .ok (.Ok (mappedBytes mapping address width)) s

def patchRAM (s : RAMMachine) (physical : Address) (byte : BitVec 8) : RAMMachine :=
  { s with mem := s.mem.insert physical.toNat byte }

/-- The platform's ordinary RAM store edge. Virtual addresses undergo actual
Sail translation to the chosen physical address, with a stable, pre-established
mapping, ordinary PMA, and without page-table bookkeeping. The permissions and
physical RAM grants belong to the environment. The checked Sail instruction
handler above this edge still computes its own address and operand bytes. -/
structure OrdinaryByteWrite (s : RAMMachine) (address physical : Address) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 1 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ byte : BitVec 8,
    (mem_write_value (.Physaddr physical) 1 byte (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  page : (split_on_page_boundary address 1).run s = .ok (1, 0) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

/-- Fetch, decode and retire with an explicitly supplied instruction executor. -/
def retireDecoded (exec : instruction → SailM ExecutionResult)
    (width : Nat) (instr : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← exec instr with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def retireFetched (exec : instruction → SailM ExecutionResult) : SailM Bool := do
  match ← fetch () with
  | .F_RVC word => retireDecoded exec 2 (← encdec_compressed_backwards word)
  | .F_Base word => retireDecoded exec 4 (← encdec_backwards word)
  | _ => pure false

end Quic.RISCV64.LinuxRAM

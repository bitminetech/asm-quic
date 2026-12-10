import Expected.QuicHpMaskRISCV64Sequence
import Expected.QuicHpMaskRISCV64Status
import Expected.QuicHpMaskRISCV64Link
import Expected.QuicHpMaskComposition

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def profile : Profile := .linuxRiscv64

def base (slide : Address) : Address := slide + profile.wrapper

def projectsCall (e : CtrEntry) (s : RAMMachine) : Prop :=
  s.regs.get? .PC = some e.call.target ∧ s.regs.get? .x1 = some e.call.resume ∧
  s.regs.get? .x2 = some e.sp ∧ s.regs.get? .x10 = some e.call.key.address ∧
  s.regs.get? .x11 = some e.call.counter.address ∧
  s.regs.get? .x12 = some e.call.input.address ∧ s.regs.get? .x13 = some e.call.output.address

/-- Actual linked callee execution between the checked JAL and wrapper resume,
with a host projection of the callee's architectural RAM view. -/
def LinkedCtrRefines (slide : Address) (beforeCall : RAMMachine)
    (entry : CtrEntry) (memory : RAMMachine → ByteModel)
    (runs : RAMMachine → RAMMachine → Prop)
    (exec : CtrEntry → List Observation → CtrExit → Prop) : Prop :=
  projectsCall entry (linkedState slide beforeCall) →
  entry.read = memory (linkedState slide beforeCall) →
  ∀ trace exit, exec entry trace exit →
    ∃ returned, runs (linkedState slide beforeCall) returned ∧
      returned.regs.get? .PC = some exit.pc ∧ returned.regs.get? .x2 = some exit.sp ∧
      returned.regs.get? .x10 = some exit.status ∧ exit.read = memory returned

structure ReturnReady (slide : Address) (s : RAMMachine) (outer : PublicEntry) : Prop where
  restored : ∃ r, SequenceReady (base slide) restoreSites s r ∧
    r.mem = s.mem ∧ r.regs.get? .x2 = some (outer.sp - 208#64) ∧
    r.regs.get? .x10 = some 0#64 ∧ LiveSite (base slide) stackPop r ∧
    let popped := loaded (base slide) stackPop r .x2 outer.sp
    LiveSite (base slide) returnSite popped ∧
    popped.regs.get? .x1 = some outer.returnPC ∧
    (currentlyEnabled .Ext_Zicfilp).run (staged (base slide) returnSite popped) =
      .ok false (staged (base slide) returnSite popped) ∧ Sail.BitVec.access outer.returnPC 0 = 0#1

def publishByte (lo hi : Address) (i : Fin 16) : BitVec 8 :=
  if i.val < 8 then (lo >>> (8 * i.val)).setWidth 8
  else (hi >>> (8 * (i.val - 8))).setWidth 8

def patchAddress (physicalLo physicalHi : Address) (i : Fin 16) : Address :=
  if i.val < 8 then physicalLo + BitVec.ofNat 64 i.val
  else physicalHi + BitVec.ofNat 64 (i.val - 8)

structure PostReady (slide : Address) (outer : PublicEntry) (returned : RAMMachine)
    (exit : CtrExit) (physical : Address → Address) (entry : CtrEntry) : Prop where
  branch : LiveSite (base slide) statusSite returned
  skipEven : Sail.BitVec.access (base slide + 90#64) 0 = 0#1
  copy : ∃ physicalLo physicalHi lo hi,
    (∀ i : Fin 16,
      physical (outer.mask + BitVec.ofNat 64 i.val) = patchAddress physicalLo physicalHi i ∧
      UInt8.ofBitVec (publishByte lo hi i) = (readBlock exit.read (entry.call.output.address + 24))[i]) ∧
    (∀ i j : Nat, i < 8 → j < 8 →
      (physicalLo + BitVec.ofNat 64 i).toNat ≠ (physicalHi + BitVec.ofNat 64 j).toNat) ∧
    CopyReady (base slide) (branchState (base slide) returned 0) physicalLo physicalHi lo hi ∧
    ReturnReady slide (copyState (base slide) (branchState (base slide) returned 0)
      physicalLo physicalHi lo hi) outer

/-- Fetched wrapper around the exact linked callee boundary. The Linux host
supplies per-site execute/read/write mappings, ABI and staged buffer
correspondence at the call, and restored spill values at the epilogue.
Physical aliases between the two mask halves are excluded. -/
def WrapperExpected : Prop :=
  ∀ slide code exec runs s beforeCall outer entry memory physical,
    SequenceReady (base slide) prefixSites s beforeCall →
    LiveSite (base slide) callSite beforeCall →
    Sail.BitVec.access (slide + profile.ctr) 0 = 0#1 →
    entry.call = profile.call slide outer →
    projectsCall entry (linkedState slide beforeCall) →
    entry.read = memory (linkedState slide beforeCall) →
    CtrReady profile slide entry →
    readBlock entry.read entry.call.key.address = readBlock (memory s) outer.key →
    readBlock entry.read entry.call.counter.address = readBlock (memory s) outer.sample →
    readBlock entry.read (entry.call.input.address + 24) = Vector.replicate 16 0 →
    CtrGuarantee profile slide code exec → LinkedCtrRefines slide beforeCall entry memory runs exec →
    (∀ trace exit returned, exec entry trace exit →
      runs (linkedState slide beforeCall) returned → returned.regs.get? .PC = some exit.pc →
      returned.regs.get? .x2 = some exit.sp → returned.regs.get? .x10 = some exit.status →
      exit.read = memory returned → PostReady slide outer returned exit physical entry) →
    ∃ returned t,
      Replay (base slide) s 33 (linkedState slide beforeCall) ∧
      runs (linkedState slide beforeCall) returned ∧ Replay (base slide) returned 20 t ∧
      t.regs.get? .PC = some outer.returnPC ∧ t.regs.get? .x2 = some outer.sp ∧
      t.regs.get? .x10 = some 0#64 ∧
      ∀ i : Fin 16, t.mem[(physical (outer.mask + BitVec.ofNat 64 i.val)).toNat]? =
        some ((block (readBlock (memory s) outer.key) (readBlock (memory s) outer.sample))[i]).toBitVec

end Quic.HpMask.RISCV64

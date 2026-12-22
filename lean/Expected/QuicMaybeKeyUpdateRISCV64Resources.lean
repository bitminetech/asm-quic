import Expected.QuicMaybeKeyUpdateRISCV64TimerOps

noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false



structure Resources (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  extent : base.toNat + 428 ≤ 2^64
  loaded : ∀ i < 428, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 428, ¬ writes p s (p.physical (offset base i)).toNat
  roleValue : role (pointers base s) (view p s).byteAt = 0 ∨ role (pointers base s) (view p s).byteAt = 1
  phaseValue : phase (pointers base s) (view p s).byteAt = 0 ∨ phase (pointers base s) (view p s).byteAt = 1
  childAlign : (childPC base).toNat % 4 = 0
  nextAlign : (nextPC base).toNat % 4 = 0
  expandAlign : (expandPC base).toNat % 4 = 0
  copyAlign : (copyPC base).toNat % 4 = 0
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 428 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  inputs : Buffers (bottom s) 1984 (pointers base s)
  labels : Constants (pointers base s) (view p s).byteAt
  expandSep : ∀ i < 160, ¬extra p s (p.physical (offset (stack s) i)).toNat
  tmpSep : ∀ i < 104, ¬owns p (tmp s) 32 (p.physical (offset (stack s) i)).toNat
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 1984 a → ¬outer p s (p.physical a).toNat
  grants : Grants p base s perm

def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d e f g h i j k l m n u v,
    Path base s log.initial a ∧ log.initial.length = 26 ∧
    Quic.Copy.RISCV64.ObservedReplay a log.save b ∧ log.save.length = 51 ∧
    Path base b log.promote c ∧ log.promote.length = 13 ∧
    Quic.Copy.RISCV64.ObservedReplay c log.move d ∧ log.move.length = 51 ∧
    Path base d log.start e ∧ log.start.length = 15 ∧
    Update p base e f perm log.client ∧ Path base f log.first g ∧ log.first.length = 11 ∧
    Quic.Copy.RISCV64.ObservedReplay g log.copyClient h ∧ log.copyClient.length = 37 ∧
    Path base h log.repeatStep i ∧ log.repeatStep.length = 17 ∧
    Update p base i j perm log.server ∧ Path base j log.second k ∧ log.second.length = 11 ∧
    Quic.Copy.RISCV64.ObservedReplay k log.copyServer l ∧ log.copyServer.length = 37 ∧
    Path base l log.setup m ∧ log.setup.length ≤ 15 ∧
    Call p base m n perm log.tx ∧ Path base n log.restore u ∧ log.restore.length = 5 ∧
    Next p base u v perm log.next ∧ Path base v log.final out ∧ log.final.length = 21 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (conn s+1944) ∧
    Post (bottom s) 1984 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

end Quic.KeyUpdate.RISCV64

namespace Quic.PhaseStart.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (apart extent connectionSize)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

structure Resources (p : Placement) (c : Call) : Prop where
  codeExtent : c.base.toNat + bytes.length ≤ 2^64
  ptoLow : 0x73f0 ≤ c.base.toNat
  contiguous : ∀ a ∈ writeLocations c, ∀ j < 8,
    p.physical (relativeAddress a j) = relativeAddress (p.physical a) j
  separateWords : ∀ a ∈ writeLocations c, ∀ b ∈ writeLocations c ++ keptInputs c, a ≠ b →
    apart (p.physical a) 8 (p.physical b) 8
  keptSeparate : ∀ a ∈ keptInputs c, ∀ i < 8, ¬ writes p c (p.physical (relativeAddress a i)).toNat
  ptoConn : apart (ptoBase c) Quic.PTOPeriodUncapped.RISCV64.bytes.length c.conn connectionSize
  ptoStack : apart (ptoBase c) Quic.PTOPeriodUncapped.RISCV64.bytes.length (frameBase c) 48
  platform : Boundary p c
  leaf : Nonempty (LeafRAM p c)
  code : ∀ i < bytes.length, (view p c.initial).byteAt (relativeAddress c.base i) = bytes[i]!.toBitVec
  pad : mappedBytes (view p c.initial) (relativeAddress c.base 78) 2 = 0x0001#16
  unique : ∀ a ∈ writeLocations c, ∀ j < 8, ∀ b,
    p.physical (relativeAddress a j) = p.physical b → relativeAddress a j = b

end Quic.PhaseStart.RISCV64

namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.KeyUpdate (Args role writable)
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false


def placement (p : Placement) : Quic.PhaseStart.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.readable⟩

def timer (base : Address) (s t : RAMMachine) : Quic.PhaseStart.RISCV64.Call :=
  ⟨t,timerPC base,conn s,statePtr s+208,stack s,offset base 116⟩

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  update : ∀ t, stackPointer t = stack s → conn t = conn s → AccessFrame s t (outer p s) →
    Quic.KeyUpdate.RISCV64.Resources p (updatePC base) t perm
  phase : ∀ t, AccessFrame s t (writes p s) →
    Quic.PhaseStart.RISCV64.Resources (placement p) (timer base s t)

end Quic.MaybeKeyUpdate.RISCV64

import Proofs.QuicHpCoreRISCV64Ready
import Proofs.QuicHkdfExtractRISCV64Return

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Native (Match)
attribute [local irreducible] Arm64.Memory.read64


open Crypto.ARM64.Imported (read8_of_cell)
variable {d : CPU} {c : WrapperInvocation (childPC base)}

structure Returned (p : Placement) (base : Address) (s u : RAMMachine) : Prop where
  pos : At p base s u 76
  sp : HasWord u 2 (stack s)
  status : HasWord u 10 0
  maskPtr : HasWord u 18 (mask s)
  slots : Slots p s u
  output : ∀ i : Fin 16, (view p u).byteAt (atByte (slot s 22) i.val) =
    (expected (pointers s) (view p s).byteAt)[i].toBitVec

theorem survive (e : Entry p base s perm) (h : Issued p base s t)
    (a : Arguments base s c.cpu) (before : Match (scope p base s t perm) t c.cpu)
    (after : Match (scope p base s t perm) u d) (eff : ChildResult c d) : Slots p s u := by
  intro i hi
  refine Eq.trans ?_ (h.memory.slots i hi)
  apply mapped_agrees
  intro j hj
  let x := slot s i + BitVec.ofNat 64 j
  have value : x.toNat = (stack s).toNat + (8 * i + j) := by
    have addr : x = atByte (stack s) (8 * i + j) := by rw [← plus];rfl
    rw [addr,(floor e).index (by omega)]
  have stackBase : (wrapperAllocation c.cpu).base = bottom s := by
    change c.cpu.reg 2#5 - 1488 = _
    rw [a.sp]
    unfold stack bottom;bv_omega
  have outputBase : c.cpu.reg 13#5 + 8#64 = atByte (stack s) 160 := by
    rw [a.output,slot,offset,BitVec.add_assoc];rfl
  have low := (floor e).index (i:=160) (by decide)
  have right := (total e).index (i:=1488) (by decide)
  rw [stackAt] at right
  have outStack : ¬(wrapperAllocation c.cpu).Contains x := by
    rw [Crypto.Baseline.Region.Contains,stackBase]
    change ¬(_ ∧ x.toNat < (bottom s).toNat + 1488)
    omega
  have outBuf : ¬within (c.cpu.reg 13#5 + 8#64) 32 x := by
    rw [outputBase,within,low];omega
  exact (after.mirror x).trans ((read8_of_cell _ (eff.frame x outStack outBuf)).trans (before.mirror x).symm)

theorem returned (e : Entry p base s perm) (h : Issued p base s t)
    (eq : c.cpu = cpu p base t perm) (k : c.key = keyBytes p s) (b : c.counter = sampleBytes p s)
    (after : Match (scope p base s t perm) u d) (eff : ChildResult c d) :
    Returned p base s u := by
  have a : Arguments base s c.cpu := eq.symm ▸ h.args (perm:=perm)
  have before : Match (scope p base s t perm) t c.cpu := eq.symm ▸ h.matched (perm:=perm)
  have frame : Frame t u (writes p s) :=
    ⟨Quic.HkdfExtract.RISCV64.kept before.regs after.regs eff.abi.platform after.live.1,after.live.2⟩
  have save : d.reg 18#5 = c.cpu.reg 18#5 := eff.abi.saved ⟨3,by decide⟩
  refine ⟨⟨after.regs.pc.trans (congrArg some (eff.abi.returns.trans a.ret)),frame_trans h.frame frame⟩,
    (Native.x2 after.regs).trans (congrArg some (eff.abi.stack.trans a.sp)),
    (Native.x10 after.regs).trans (congrArg some eff.status),
    (Native.x18 after.regs).trans (congrArg some (save.trans a.dst)),survive e h a before after eff,?_⟩
  intro i
  have out : c.cpu.reg 13#5 + 24#64 = slot s 22 := by
    rw [a.output,slot,offset,BitVec.add_assoc];rfl
  have byte := eff.bytes i
  rw [k,b,out] at byte
  exact (after.mirror _).trans byte

theorem Issued.invoke (h : Issued p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    ∃ (c : WrapperInvocation (childPC base)) (u : RAMMachine), c.cpu = cpu p base t perm ∧
      c.input = zeroInput ∧ Linux.Run t (wrapperEvents c) u ∧
      (wrapperEvents c).length ≤ c.bound ∧ Returned p base s u ∧
      ∀ group ∈ wrapperEvents c, ∀ a ∈ group, Native.GrantAt (scope p base s t perm) a := by
  obtain ⟨c,eq,z,cap,k,b⟩ := h.ready e g
  obtain ⟨d,exec,len,eff⟩ := child c z cap
  rw [eq] at exec
  obtain ⟨u,run,after,_,rights⟩ := Linux.path (g.platform t h.frame) (g.fetch t h.frame)
    h.matched (h.loaded g) exec
  exact ⟨c,u,eq,z,run,len,returned e h eq k b after eff,rights⟩

#print axioms Issued.invoke

end Quic.HpCore.RISCV64

import Proofs.QuicHpCoreRISCV64Layout
import Proofs.QuicHpCoreRISCV64Run
import Proofs.QuicHpCoreRISCV64Child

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


def cpu (p : Placement) (base : Address) (t : Machine) (perm : Native.Rights) : CPU :=
  ⟨childPC base, Vector.ofFn fun i => (readGpr t (BitVec.ofNat 5 i.val)).getD 0,
    Arm64.Memory.ofFn (view p t).byteAt perm⟩

def scope (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) : Native.Scope :=
  let rights := (cpu p base t perm).mem.perm
  ⟨p,t,fun a => (rights a).r = true,
    fun a => ((rights a).w && !(rights a).x) = true,childPC base,fun i => ¬writes p s i⟩

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  platform : ∀ t, Frame s t (writes p s) → Native.Platform (scope p base s t perm)
  fetch : ∀ t, Frame s t (writes p s) → Linux.CodeFetch (scope p base s t perm) (childPC base)
  code : CtrCodeLoaded (childPC base) (cpu p base s perm).mem
  immutable : ∀ a, codeBytes (childPC base) a → ¬ writes p s (p.physical a).toNat
  literals : CtrLiteralsLoaded (childPC base) (cpu p base s perm).mem
  table : ∀ i : Fin 10, ¬writes p s (p.physical (literalAddress (childPC base) i)).toNat
  access : ∀ t, Frame s t (writes p s) →
    let c := cpu p base t perm
    c.reg 2#5 = stack s → c.reg 10#5 = key s →
    c.reg 11#5 = slot s 24 → c.reg 12#5 = slot s 14 → c.reg 13#5 = slot s 19 →
    c.mem.read64 (c.reg 12#5+8) = 24 → wrapperInputCount c = 16 → wrapperOutputCapacity c = 40 →
    WrapperCallRegions (childPC base) c 40 40 ∧ CodeExecutable (childPC base) c ∧
      ScopedPermissions (wrapperScope (childPC base) c 40 40) c.mem

theorem Issued.matched (h : Issued p base s t) :
    Match (scope p base s t perm) t (cpu p base t perm) := by
  refine ⟨⟨h.pc,?_⟩,fun _ => rfl,⟨⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,fun _ h => h⟩,fun _ _ => rfl⟩⟩
  intro r
  obtain ⟨v,hv⟩ := Native.initialized_gpr h.memory.init r
  by_cases zero : r = 0
  · subst r;rfl
  rw [CPU.reg,if_neg zero]
  simp [cpu,hv]

theorem samePerm (a : Address) :
    (cpu p base t perm).mem.perm a = (cpu p base s perm).mem.perm a := by
  simp only [cpu,Arm64.Memory.perm,Arm64.Memory.ofFn]
  cases perm a <;> rfl

theorem Issued.loaded (h : Issued p base s t) (g : Grants p base s perm) :
    Linux.Loaded (scope p base s t perm) (childPC base) (cpu p base t perm) := by
  have same (a : Address) (free : ¬ writes p s (p.physical a).toNat) :
      (cpu p base t perm).mem.read8 a = (cpu p base s perm).mem.read8 a :=
    congrArg (fun b : Option (BitVec 8) => b.getD 0) (h.frame.2 _ free)
  refine ⟨⟨?_,?_⟩,fun _ => id,fun _ => id⟩
  · intro r i hi
    exact (congrArg UInt8.ofBitVec (same _ (g.immutable _ ⟨r,i,by omega,rfl⟩))).trans (g.code.bytes r i hi)
  · intro r i hi
    simpa only [samePerm (t:=s) (s:=t)] using g.code.readOnly r i hi

theorem Issued.table (h : Issued p base s t) (g : Grants p base s perm) :
    CtrLiteralsLoaded (childPC base) (cpu p base t perm).mem := by
  constructor
  · intro i
    exact (congrArg (fun b : Option (BitVec 8) => b.getD 0) (h.frame.2 _ (g.table i))).trans (g.literals.bytes i)
  · intro i
    simpa only [samePerm (t:=s) (s:=t)] using g.literals.immutable i

theorem Issued.memWord (h : Issued p base s t) (a : Addr) :
    (cpu p base t perm).mem.read64 a = rd p t a := by
  rw [← readValue_eight,← (h.matched (perm:=perm)).mirror.read]
  rfl

structure Arguments (base : Address) (s : RAMMachine) (c : CPU) : Prop where
  ret : c.reg 1#5 = offset base 76
  sp : c.reg 2#5 = stack s
  keyAt : c.reg 10#5 = key s
  sampleAt : c.reg 11#5 = slot s 24
  input : c.reg 12#5 = slot s 14
  output : c.reg 13#5 = slot s 19
  dst : c.reg 18#5 = mask s
  start : c.mem.read64 (c.reg 12#5+8) = 24
  count : wrapperInputCount c = 16
  capacity : wrapperOutputCapacity c = 40

theorem Issued.args (h : Issued p base s t) : Arguments base s (cpu p base t perm) := by
  have m := h.matched (perm:=perm)
  have layout := h.layout _ (h.memWord (perm:=perm))
  have r1 : (cpu p base t perm).reg 1#5 = offset base 76 := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.ret
  have r2 : (cpu p base t perm).reg 2#5 = stack s := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.sp
  have r10 : (cpu p base t perm).reg 10#5 = key s := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.keyPtr
  have r11 : (cpu p base t perm).reg 11#5 = slot s 24 := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.samplePtr
  have r12 : (cpu p base t perm).reg 12#5 = slot s 14 := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.input
  have r13 : (cpu p base t perm).reg 13#5 = slot s 19 := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.output
  have r18 : (cpu p base t perm).reg 18#5 = mask s := by
    apply Option.some.inj
    rw [← m.regs.gprs]
    exact congrArg (Option.map (fun x : Addr => x)) h.maskPtr
  refine ⟨r1,r2,r10,r11,r12,r13,r18,?_,?_,?_⟩
  · rw [r12];exact layout.start
  · unfold wrapperInputCount;rw [r12];exact layout.count
  · unfold wrapperOutputCapacity;rw [r13];exact layout.capacity

end Quic.HpCore.RISCV64

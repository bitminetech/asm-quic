import Proofs.QuicExpandLabelRISCV64Launch
import Proofs.QuicExpandLabelRISCV64Sail
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract.RISCV64 (Loaded)
local notation "expandRoutine" => Crypto.HKDFSHA256.RISCV64.expand
open Native (Match)
variable {c d : CPU}

def cpu (p : Placement) (base : Address) (t : Machine) (perm : Native.Rights) : CPU :=
  ⟨routinePC base expandRoutine, Vector.ofFn fun i => (readGpr t (BitVec.ofNat 5 i.val)).getD 0,
    Arm64.Memory.ofFn (view p t).byteAt perm⟩


theorem matched (h : Entered p base s t) :
    Match (scope p base s t perm) t (cpu p base t perm) := by
  refine ⟨⟨h.pc,?_⟩,fun _ => rfl,⟨⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,fun _ h => h⟩,fun _ _ => rfl⟩⟩
  intro r
  obtain ⟨v,hv⟩ := Native.initialized_gpr h.held.init r
  by_cases zero : r = 0
  · subst r;rfl
  rw [CPU.reg,if_neg zero]
  simp [cpu,hv]


theorem reg1Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 1 = offset base 436 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.ra

theorem reg2Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 2 = stack s := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.held.sp

theorem reg10Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 10 = slot s 14 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.key

theorem reg11Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 11 = slot s 21 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.msg

theorem reg12Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 12 = slot s 34 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.len

theorem reg13Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 13 = slot s 35 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.work

theorem reg14Eq (g : Entered p base s t) (h : Match (scope p base s t perm) t c) :
    c.reg 14 = slot s 61 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.out

theorem stackSlot (s : RAMMachine) (i : Nat) :
    atByte (bottom s) (928 + 8 * i) = slot s i := by rw [← plus,stackAt];rfl

theorem grant (e : Entry p base s perm) (g : Entered p base s t) (r : Routine) (mem : r ∈ bodies) :
    RoutineGrant (hmacPC base) r (cpu p base t perm).mem := by
  obtain ⟨align,_,body,exec⟩ := e.routines r mem
  refine ⟨?_,align,exec _⟩
  intro i hi
  obtain ⟨value,free⟩ := body i hi
  exact (congrArg (fun b : Option (BitVec 8) => b.getD 0) (g.frame.2 _ free)).trans value

theorem shaGrant (e : Entry p base s perm) (g : Entered p base s t) :
    ShaCode (shaPC base) (cpu p base t perm).mem := by
  refine ⟨?_,e.shaAlign,e.shaEnd,e.imageRead _,e.textExecute _,e.imageReadOnly _⟩
  intro i hi
  exact (congrArg (fun b : Option (BitVec 8) => b.getD 0) (g.frame.2 _ (e.shaSep i hi))).trans (e.shaLoaded i hi)

theorem loaded (e : Entry p base s perm) (g : Entered p base s t) :
    Loaded (scope p base s t perm) (hmacPC base) (cpu p base t perm) := by
  have grant := shaGrant e g
  refine ⟨rfl,grant.loaded,grant.readonly,?_,?_⟩ <;> intro a <;>
    simp only [scope,cpu,Arm64.Memory.perm,Arm64.Memory.ofFn] <;> cases perm a <;> exact id

end Quic.ExpandLabel.RISCV64

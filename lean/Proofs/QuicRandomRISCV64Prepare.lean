import Proofs.QuicRandomRISCV64Call
import Expected.QuicRandomRISCV64Outcome


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Native (Match inside)
attribute [local irreducible] Crypto.RISCV64.image callCode
variable {c d : CPU} {z : RAMMachine}

def cpu (p : Placement) (base : Address) (t : Machine) (perm : Native.Rights) : CPU :=
  ⟨shaPC base, Vector.ofFn fun i => (readGpr t (BitVec.ofNat 5 i.val)).getD 0,
    Arm64.Memory.ofFn (view p t).byteAt perm⟩

def message (p : Placement) (s t : Machine) : ByteList :=
  ⟨64,24,(dataBytes p t (buf s + 24) 40).toByteArray⟩

theorem count : (message p s t).bytes.size = 40 := by simp [message,dataBytes]

theorem matched (h : Entered p base s z t) :
    Match (scope p base s t) t (cpu p base t perm) := by
  refine ⟨⟨h.pc,?_⟩,fun _ => rfl,⟨⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,fun _ h => h⟩,fun _ _ => rfl⟩⟩
  intro r
  obtain ⟨v,hv⟩ := Native.initialized_gpr h.init r
  by_cases zero : r = 0
  · subst r;rfl
  rw [CPU.reg,if_neg zero]
  simp [cpu,hv]

theorem reg1Eq (g : Entered p base s z t) (h : Match (scope p base s t) t c) :
    c.reg 1 = offset base 96 := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.ret

theorem reg2Eq (g : Entered p base s z t) (h : Match (scope p base s t) t c) :
    c.reg 2 = stack s := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.sp

theorem reg10Eq (g : Entered p base s z t) (h : Match (scope p base s t) t c) :
    c.reg 10 = buf s := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.arg

theorem reg11Eq (g : Entered p base s z t) (h : Match (scope p base s t) t c) :
    c.reg 11 = digestPtr s := by
  apply Option.some.inj
  rw [← h.regs.gprs]
  exact congrArg (Option.map (fun x : Addr => x)) g.dest

theorem baseEq (g : Entered p base s z t) (h : Match (scope p base s t) t c) :
    entryStack c = stack s - 480 := by
  unfold entryStack
  rw [reg2Eq g h]

theorem header (g : Entered p base s z t) (h : Match (scope p base s t) t c) (i : Nat) :
    c.mem.read64 (c.reg 10 + BitVec.ofNat 64 i) = rd p t (buf s + BitVec.ofNat 64 i) := by
  rw [reg10Eq g h,← readValue_eight,← h.mirror.read]
  rfl

private theorem byteAt (p : Placement) (m : Machine) (addr : Addr) (n i : Nat) (hi : i < n) :
    (view p m).byteAt (addr + BitVec.ofNat 64 i) = ((dataBytes p m addr n).toByteArray.get! i).toBitVec := by
  have fit : i < (List.range n).length := by simpa
  simp [ByteArray.get!,dataBytes]
  rw [List.getElem?_eq_getElem fit]
  simp

theorem payload (g : Entered p base s z t) (h : Match (scope p base s t) t c)
    (i : Fin (message p s t).bytes.size) :
    c.mem.read8 (c.reg 10+BitVec.ofNat 64 ((message p s t).offset + i.val)) =
      ((message p s t).bytes.get! i.val).toBitVec := by
  change c.mem.read8 (c.reg 10 + BitVec.ofNat 64 (24 + i.val)) = _
  rw [reg10Eq g h,← h.mirror,BitVec.ofNat_add,← BitVec.add_assoc]
  exact byteAt p t (buf s + 24) 40 _ (Nat.lt_of_lt_of_eq i.isLt count)

end Quic.Random.RISCV64

import Proofs.QuicCryptoOutRISCV64Send
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem Transfer.stateValue (k : Transfer a s) : Quic.TlsAppend.RISCV64.reg s .x10 = a.b.state + BitVec.ofNat 64 a.x.request.transcript := by
  have now : s.regs.get? .x10 = some (a.b.state + BitVec.ofNat 64 a.x.request.transcript) := k.state
  simp [Quic.TlsAppend.RISCV64.reg,now]

theorem Transfer.msgValue (k : Transfer a s) : Quic.TlsAppend.RISCV64.reg s .x11 = a.b.msg := by
  have now : s.regs.get? .x11 = some (a.b.msg) := k.msg
  simp [Quic.TlsAppend.RISCV64.reg,now]

theorem Transfer.descValue (k : Transfer a s) : Quic.TlsAppend.RISCV64.reg s .x12 = a.b.descriptor .linuxRV := by
  have now : s.regs.get? .x12 = some (a.b.descriptor .linuxRV) := k.desc
  simp [Quic.TlsAppend.RISCV64.reg,now]

theorem Transfer.spValue (k : Transfer a s) : Quic.TlsAppend.RISCV64.reg s .x2 = frameBase a.b := by
  have now : s.regs.get? .x2 = some (frameBase a.b) := k.sp
  simp [Quic.TlsAppend.RISCV64.reg,now]

theorem Transfer.offset (e : Loaded load a) (k : Transfer a s) :
    Quic.TlsAppend.RISCV64.offsetWord (guest a s) = 0 := by
  change mappedBytes (mapping a s) ((Quic.TlsAppend.RISCV64.reg s .x12) + 8) 8 = 0
  rw [k.descValue]
  have hi := e.geometry.descriptorCells.2.1
  exact (mappedWord (m := bytes a s) hi.fit rfl).trans k.args.offset

theorem Transfer.stack (k : Transfer a s) : Quic.TlsAppend.RISCV64.reg s .x2 = a.b.childSP .linuxRV := by
  rw [k.spValue,frame_eq _,Buffers.childSP]
  rw [show Quic.Put24.Contract.Profile.linuxRV.stack = 0 by rfl];bv_omega

theorem Transfer.reads (e : Loaded load a) (k : Transfer a s) :
    (mappedBytes (mapping a s) (a.b.state + BitVec.ofNat 64 a.x.request.transcript) 8).toNat = a.x.used ∧
    (mappedBytes (mapping a s) (a.b.descriptor .linuxRV) 8).toNat = a.x.request.count := by
  have used := k.args.used e.geometry e.input (extentBound e)
  have lo := e.geometry.descriptorCells.1
  have current : mappedBytes (mapping a s) (a.b.state + BitVec.ofNat 64 a.x.request.transcript) 8 = BitVec.ofNat 64 a.x.used :=
    (mappedWord (m := bytes a s) used.fit rfl).trans used.value
  have len : mappedBytes (mapping a s) (a.b.descriptor .linuxRV) 8 = BitVec.ofNat 64 a.x.request.count :=
    (mappedWord (m := bytes a s) lo.fit rfl).trans k.args.count
  have small : a.x.used < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  rw [current,len,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (count_lt e)]
  exact ⟨rfl,rfl⟩

attribute [local irreducible] Input.used HeapAlloc.readLE

theorem Transfer.bodyKey (e : Loaded load a) (k : Transfer a s) (l : Load .linuxRV)
    (call : l.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.RISCV64.key l (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)) =
      {a.b.appendKey .linuxRV a.x.request a.x.used with entry := l.actualEntry, sourceBase := none} := by
  have ret : TlsAppend.continuation l = a.b.resume .linuxRV .append := by
    have h : TlsAppend.continuation a.calls.append = a.b.resume .linuxRV .append :=
      Registered.resume e.link e.located e.incoming.1 .append
    unfold TlsAppend.continuation
    rw [call];exact h
  obtain ⟨used,len⟩ := k.reads e
  have r2 : Quic.TlsAppend.RISCV64.reg (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)).machine .x2 = Quic.TlsAppend.RISCV64.reg s .x2 := by
    unfold Quic.TlsAppend.RISCV64.reg
    simp only [Quic.TlsAppend.RISCV64.afterPrefix,Quic.TlsAppend.RISCV64.midway,Quic.TlsAppend.RISCV64.advance]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)];rfl
  have r10 : Quic.TlsAppend.RISCV64.reg (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)).machine .x10 = Quic.TlsAppend.RISCV64.reg s .x10 := by
    unfold Quic.TlsAppend.RISCV64.reg
    simp only [Quic.TlsAppend.RISCV64.afterPrefix,Quic.TlsAppend.RISCV64.midway,Quic.TlsAppend.RISCV64.advance]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)];rfl
  have r12 : Quic.TlsAppend.RISCV64.reg (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)).machine .x12 = Quic.TlsAppend.RISCV64.reg s .x12 := by
    unfold Quic.TlsAppend.RISCV64.reg
    simp only [Quic.TlsAppend.RISCV64.afterPrefix,Quic.TlsAppend.RISCV64.midway,Quic.TlsAppend.RISCV64.advance]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)];rfl
  have r11 : Quic.TlsAppend.RISCV64.reg (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)).machine .x11 = Quic.TlsAppend.RISCV64.reg s .x11 + Quic.TlsAppend.RISCV64.offsetWord (guest a s) := by
    unfold Quic.TlsAppend.RISCV64.reg
    simp only [Quic.TlsAppend.RISCV64.afterPrefix,Quic.TlsAppend.RISCV64.midway,Quic.TlsAppend.RISCV64.advance]
    rw [read_put_other _ _ _ _ (by decide),read_put];rfl
  have read (u : Address) : Quic.TlsAppend.RISCV64.read64 (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)) u = mappedBytes (mapping a s) u 8 := rfl
  unfold Quic.TlsAppend.RISCV64.key
  dsimp only
  rw [r10,r11,r12,r2,read,read,ret,k.offset e,show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _,
    k.stateValue,k.msgValue,k.descValue,k.stack,used,len]
  simp only [Buffers.appendKey,guest,Quic.TlsAppend.RISCV64.afterPrefix]

theorem Transfer.key (e : Loaded load a) (k : Transfer a s) :
    Quic.TlsAppend.RISCV64.alignedKey a.calls.append (guest a s) =
      a.b.appendKey .linuxRV a.x.request a.x.used := by
  have raw := k.bodyKey e a.calls.append rfl
  change ({Quic.TlsAppend.RISCV64.key a.calls.append (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)) with
    extent := (Quic.TlsAppend.RISCV64.offsetWord (guest a s)).toNat + a.b.msgSize,
    sourceBase := some (Quic.TlsAppend.RISCV64.reg s .x11), sourceOffset := (Quic.TlsAppend.RISCV64.offsetWord (guest a s)).toNat} : TlsAppend.Public) = _
  rw [raw,k.offset e,k.msgValue,← e.located.append]
  simp [Buffers.appendKey]

end Quic.CryptoOut.RISCV64

import Proofs.QuicTPWriteRISCV64FrameBack

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64.RegisteredTarget (Call model inputs)
open Quic.StreamFree.Registered (subvalid)
open Quic.HeapAlloc.Registered (offset_in)

variable {c : Call} {log : CallLog}

theorem byteAtAddress (a : Invocation) (s : RAMMachine) (x : Address) :
    bytes a s x.toNat = UInt8.ofBitVec ((s.mem[(a.physical x).toNat]?).getD 0) := by
  unfold bytes mappedBytesView
  rw [if_pos x.isLt,BitVec.ofNat_toNat]
  rfl

theorem Loaded.notStack (e : Loaded l a) {q : Address} (no : ¬ IntegerArea .linuxRV a.b q)
    (d : Certificate a k s key v c) : ¬ TPInt.RISCV64.onStack c.plan (a.physical q).toNat := by
  rintro ⟨i,hi,hit⟩
  rw [c.stack _ hi,d.phys,d.input] at hit
  have valid := subvalid e.geometry.scratch e.geometry.stackLoan
  have inc := offset_in valid (e.tempIn (m := i) (n := 1) hi (by decide)) (by decide : 0 < 1)
  simp at inc
  have id := e.byteUnique (e.geometry.loanFit (.inl inc)) (y := q) (BitVec.eq_of_toNat_eq hit.symm)
  exact no (.inl (id ▸ inc))

theorem Loaded.notOutput (e : Loaded l a) {q : Address} (no : ¬ IntegerArea .linuxRV a.b q)
    (i : Nat) (hi : i < 32) :
    (a.physical q).toNat ≠ (a.physical (field .linuxRV a.b 32 + BitVec.ofNat 64 i)).toNat := by
  intro hit
  have valid := subvalid e.geometry.scratch e.geometry.outFit
  have inc := offset_in valid (w := 32) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  have id := e.byteUnique (e.geometry.loanFit (.inr inc)) (y := q) (BitVec.eq_of_toNat_eq hit.symm)
  exact no (.inr (id ▸ inc))

theorem Certificate.served (d : Certificate a k s key v c) (e : Loaded l a)
    (w : TPInt.Registered.Witness model c t log) :
    t.regs.get? .x10 = some 0 ∧ Served .linuxRV a.b (bytes a s) (bytes a t) key v := by
  obtain ⟨id,val,cap⟩ := d.contents
  obtain ⟨status,pub⟩ := encoded w key v id val cap
  have bound : (TPInt.encode key v).length ≤ 17 := by
    have same := TPInt.Registered.wireEncode (inputs c)
    rw [show (⟨(inputs c).id.toNat,(inputs c).idValid⟩ : Varint) = key from Fin.ext id,
      show (⟨(inputs c).value.toNat,(inputs c).valueValid⟩ : Varint) = v from Fin.ext val] at same
    rw [same]
    exact (TPInt.Registered.wireSpec _).1.2
  dsimp only [model] at pub
  rw [d.initial] at pub
  obtain ⟨size,wire,other⟩ := pub
  refine ⟨status,?_,?_,?_⟩
  · intro q no
    rw [byteAtAddress,byteAtAddress,other _ (e.notStack no d)]
    · intro i hi
      rw [c.header _ hi,d.phys,d.input]
      exact e.notOutput no i (by omega)
    · intro i hi
      rw [c.payload _ (by omega),d.phys,d.input,BitVec.add_assoc]
      have dis := e.notOutput no (8 + i) (by omega)
      rw [BitVec.ofNat_add] at dis
      exact dis
  · have fit : (field .linuxRV a.b 32).toNat+8 ≤ 2^64 := by
      have valid := subvalid e.geometry.scratch e.geometry.outFit
      simp only [Region.Valid] at valid
      omega
    rw [← mappedWord fit (a := a) (s := t) rfl]
    refine TPInt.RISCV64.mappedWord (mapping a t) (field .linuxRV a.b 32) _ ?_
    intro i hi
    have cell := size i hi
    rw [c.header _ hi,d.phys,d.input] at cell
    exact congrArg (fun x : Option (BitVec 8) => x.getD 0) cell
  · intro i hi
    have room : i < 24 := by omega
    have cell := wire i hi
    rw [c.payload _ room,d.phys,d.input] at cell
    rw [← e.geometry.wireByte room,byteAtAddress]
    exact congrArg (fun x : Option (BitVec 8) => UInt8.ofBitVec (x.getD 0)) cell

end Quic.TPWrite.RISCV64

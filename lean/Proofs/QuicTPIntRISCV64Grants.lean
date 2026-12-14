import Expected.QuicTPIntRISCV64Grants
import Proofs.QuicTPIntRISCV64WriterSetup
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

private theorem mappedBit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem mappedWord (m : LinuxMapping) (p value : Address)
    (bytes : ∀ j < 8, m.byteAt (p + BitVec.ofNat 64 j) = (value >>> (8 * j)).setWidth 8) :
    mappedBytes m p 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mappedBit m p 8 _ _ byte bit]
  rw [bytes _ byte]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true, Bool.true_and]
  rw [idx]


theorem admitWidth (s : RAMMachine) (base : Address) (v : SetupData)
    (c : Quic.Vlen.RISCV64.EntryContext) (g : WidthGrant s base v c)
    (setup : SetupEntry s base v) (bound : v.value.toNat < 2^62) :
    WidthPlacement s base v c := by
  obtain ⟨_,_,_,sp,_,_,_,_,input,output⟩ := setup_equal s base v setup
  have value : Quic.Vlen.RISCV64.value c = v.value := by
    unfold Quic.Vlen.RISCV64.value
    rw [g.input,g.sharedValue]
  refine ⟨?_,g.state,value⟩
  refine ⟨g.platform,g.wordRAM,g.codeScope,g.inputScope,?_,?_,
    ?_,?_,?_,g.baseAligned,g.targetAligned,g.stackAligned,
    g.inputAligned,g.outputAligned,g.inputRegion,g.outputRegion,g.codeRegion,g.physicalRegion,
    g.inputOutput,g.codeOutput,g.outputUnprotected,?_,g.misa,g.supervisor,
    g.machine,g.privilege,g.statusReg,g.mp,g.modeGrant,g.unmasked,
    g.read,g.write,g.fetchAt⟩
  · rw [g.state,g.dest]
    simp (disch := decide) only [afterCall, read_put_other, read_put]
  · rw [g.state,g.input]
    simp (disch := decide) only [afterCall, read_put_other, read_put, input]
  · rw [g.state,g.output]
    simp (disch := decide) only [afterCall, read_put_other, read_put, output]
  · rw [g.state,g.resume]
    simp (disch := decide) only [afterCall, read_put_other, read_put]
  · rw [g.state,g.stack]
    simp (disch := decide) only [afterCall, read_put_other, read_put, sp]
  · change (Quic.Vlen.RISCV64.value c).toNat < 2^62
    rwa [value]

theorem admitWriter (s : RAMMachine) (base : Address) (k : Fin 3) (v : WriterSetupData)
    (c : Quic.Vput.RISCV64.EntryContext) (g : WriterGrant s base k v c)
    (setup : WriterSetupEntry s base k v) (bound : v.value.toNat < 2^62) :
    WriterPlacement s base k v c := by
  obtain ⟨_,_,input,cap,output,sp,_,mem⟩ := writer_setup_equal s base k v setup
  have memory : c.initial.mem = (patchWord (patchWord (patchWord s v.valuePhysical v.value)
      v.capacityPhysical 8) v.cursorPhysical v.cursor).mem := by
    rw [g.state]
    exact mem
  have value : Quic.Vput.RISCV64.value c = v.value := by
    apply mappedWord
    intro i hi
    have h := g.valueMap i hi
    rw [memory,patchWord_outside _ _ _ _ (g.vd i hi),patchWord_outside _ _ _ _ (g.vc i hi),
      patchWord_byte _ _ _ i hi] at h
    exact Option.some.inj h.symm
  have capacity : Quic.Vput.RISCV64.available c = 8 := by
    apply mappedWord
    intro i hi
    have h := g.capMap i hi
    rw [memory,patchWord_outside _ _ _ _ (g.cd i hi),patchWord_byte _ _ _ i hi] at h
    exact Option.some.inj h.symm
  refine ⟨?_,g.state,value,capacity⟩
  refine ⟨g.platform,g.wordRAM,g.codeScope,g.inputScope,g.capacityScope,?_,
    ?_,?_,?_,?_,?_,g.baseAligned,
    g.targetAligned,g.stackAligned,g.inputAligned,g.capacityAligned,g.outputAligned,g.inputRegion,
    g.capacityRegion,g.outputRegion,g.codeRegion,g.physicalRegion,g.inputOutput,g.capacityOutput,
    g.codeOutput,g.outputUnprotected,?_,g.misa,g.supervisor,g.machine,
    g.privilege,g.statusReg,g.mp,g.modeGrant,g.unmaskedInput,g.unmaskedCapacity,
    g.readInput,g.readCapacity,g.writeWidth,g.writeByte,g.fetchAt⟩
  · rw [g.state,g.dest]
    simp (disch := decide) only [afterCall, read_put_other, read_put]
  · rw [g.state,g.input]
    simp (disch := decide) only [afterCall, read_put_other, read_put, input]
  · rw [g.state,g.capacity]
    simp (disch := decide) only [afterCall, read_put_other, read_put, cap]
  · rw [g.state,g.output]
    simp (disch := decide) only [afterCall, read_put_other, read_put, output]
  · rw [g.state,g.resume]
    simp (disch := decide) only [afterCall, read_put_other, read_put]
  · rw [g.state,g.stack]
    simp (disch := decide) only [afterCall, read_put_other, read_put, sp]
  · change (Quic.Vput.RISCV64.value c).toNat < 2^62
    rwa [value]

end Quic.TPInt.RISCV64

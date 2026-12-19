import Expected.QuicIdleResetRISCV64Leaf
import Proofs.QuicIdleResetRISCV64Call
import Proofs.QuicPTOPeriodUncappedRISCV64Equal

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem slotExtent (c : Invocation) (e : Entry c) (i : Nat) (bound : i < 7) :
    extent (slot c i) 8 := by
  refine ⟨slotAlign c e i, ?_⟩
  have low := e.stackLow
  have high := c.stack.isLt
  have h : (frameBase c).toNat = c.stack.toNat - 64 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 64#64) low
  simp only [slot,address,BitVec.toNat_add,BitVec.toNat_ofNat,h]
  omega

private theorem leafAligned (c : Invocation) (e : Entry c) (ram : LeafRAM c)
    (i : Nat) (hi : i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets) :
    Sail.BitVec.access (address (ptoBase c) i) 0 = 0#1 := by
  have bounds : ∀ j ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets, j < 100 ∧ j % 2 = 0 := by decide
  obtain ⟨_,even⟩ := bounds i hi
  have low := ram.ptoLow
  have algn := e.codeAlign
  have h : (ptoBase c).toNat = c.base.toNat - 736 :=
    BitVec.toNat_sub_of_le (x := c.base) (y := 736#64) low
  apply halfword_aligned_of_toNat
  simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat,h]
  omega

private theorem recoveryInput (c : Invocation) (off : Word) (h : off ∈ recoveryOffsets) :
    c.conn + off ∈ inputsLocations c := by
  simp only [recoveryOffsets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [inputsLocations]

private def leafContext (c : Invocation) (e : Entry c) (ram : LeafRAM c) (s : RAMMachine)
    (frame : Frame c s) (args : CalleeArgs c s) : PTOContext := by
  let grant := e.localRead s frame 5 (by decide)
  have connGrant (off : Word) (h : off ∈ recoveryOffsets) : DataRead c s (c.conn+off) :=
    e.inputRead s frame (c.conn+off) (recoveryInput c off h)
      (inputUnchanged e frame (recoveryInput c off h))
  have short (i : Nat) (hi : i ∈ Quic.PTOPeriodUncapped.RISCV64.offsets) :
      i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets := by
    simp only [Quic.PTOPeriodUncapped.RISCV64.offsets,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
  exact {
    p := ⟨s, ptoBase c, c.conn, slot c 5, slot c 6, frameBase c, continuation c⟩
    map := liveMap c s
    footprint := leafFootprint c
    scope := ram.scope
    platform := ram.stableRead s frame
    pc := args.pc
    conn := args.conn
    space := args.space
    output := args.output
    sp := args.sp
    ra := args.ra
    stack := by
      have a := e.stackAlign
      have b := e.stackLow
      change (frameBase c).toNat % 16 = 0
      rw [show (frameBase c).toNat = c.stack.toNat - 64 from
        BitVec.toNat_sub_of_le (x := c.stack) (y := 64#64) b]
      omega
    target := codeEven c e 30
    misa := (frame.1 .misa (by simp [preserved,ScratchRegister])).trans ram.misa
    supervisor := (frame.1 .senvcfg (by simp [preserved,ScratchRegister])).trans ram.senvcfg
    machine := (frame.1 .menvcfg (by simp [preserved,ScratchRegister])).trans ram.menvcfg
    privilege := grant.user
    mstatus := grant.mstatus
    mode := grant.mode
    stateExtent := ram.connExtent
    spaceExtent := slotExtent c e 5 (by decide)
    outputExtent := slotExtent c e 6 (by decide)
    codeExtent := by
      change (ptoBase c).toNat + 100 ≤ 2^64
      have h := ram.ptoLow
      rw [show (ptoBase c).toNat = c.base.toNat - 736 from
        BitVec.toNat_sub_of_le (x := c.base) (y := 736#64) h]
      have hf := c.base.isLt
      omega
    separateCode := ram.connCode
    separateSpace := ram.connSpace
    separateOutput := ram.connOutput
    codeAligned := fun i hi => leafAligned c e ram i (short i hi)
    codeScope := fun i hi => ram.fetchScope i (short i hi)
    code := fun i hi => ram.fetch s frame i (short i hi)
    readScope := ram.packetSpace
    readable := grant.ordinary
    unmasked := grant.unmasked
    allAligned := leafAligned c e ram
    allScope := ram.fetchScope
    allCode := ram.fetch s frame
    connScope := ram.connection
    connReadable := fun off h => (connGrant off h).ordinary
    connUnmasked := fun off h => (connGrant off h).unmasked }

private def leafOutput (c : Invocation) (e : Entry c) (ram : LeafRAM c) (s : RAMMachine)
    (frame : Frame c s) (args : CalleeArgs c s) :
    Quic.PTOPeriodUncapped.RISCV64.OutputRAM (leafContext c e ram s frame args) where
  physical := c.physical (slot c 6)
  platform := ram.stableWrite s frame
  writable := e.store s frame (slot c 6) (localSlot c 6 (by decide))
  separated := by
    intro i hi h
    rcases h with outer | ⟨j,hj,alias⟩
    · exact e.writableUnprotected (slot c 6) (localSlot c 6 (by decide)) i hi outer
    · have ne : slot c 5 ≠ slot c 6 := by
        unfold slot address
        intro same
        have bad := (BitVec.add_right_inj (frameBase c)).mp same
        contradiction
      have apart := e.distinctLocal (slot c 5) (localSlot c 5 (by decide))
        (slot c 6) (localSlot c 6 (by decide)) ne
      exact apart j hj i hi (BitVec.eq_of_toNat_eq alias)
  separateSpace := by
    intro i hi j hj same
    have eq : BitVec.ofNat 64 (40 + i) = BitVec.ofNat 64 (48 + j) := by
      apply (BitVec.add_right_inj (frameBase c)).mp
      simpa only [slot,address,BitVec.ofNat_add,← BitVec.add_assoc] using same
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at h
    omega
  separateCode := ram.outputCode

private theorem leafWords (c : Invocation) (e : Entry c) (ram : LeafRAM c) (s prior : RAMMachine)
    (frame : Frame c s) (args : CalleeArgs c s) (memory : s.mem = (callMemory c prior).mem) :
    Quic.PTOPeriodUncapped.RISCV64.inputs (leafContext c e ram s frame args).toContext = ptoInputs c := by
  let earlier := patchWord prior (c.physical (slot c 4)) (waitWord c)
  have space := (mappedMemEq c s (callMemory c prior) (slot c 5) memory).trans
    (mappedWrite c e earlier (slot c 5) 2 (localSlot c 5 (by decide)))
  have stable (off : Word) (ho : off ∈ recoveryOffsets) :=
    inputStable c s e frame (c.conn+off) (recoveryInput c off ho)
  have smooth := stable smoothOffset (by simp [recoveryOffsets])
  have variance := stable varianceOffset (by simp [recoveryOffsets])
  have delay := stable delayOffset (by simp [recoveryOffsets])
  have count := stable countOffset (by simp [recoveryOffsets])
  have pack (a b c d e f g h i j : Word)
      (ha : a = f) (hb : b = g) (hc : c = h) (hd : d = i) (he : e = j) :
      Quic.PTOPeriodUncapped.PublicWords.mk a b c d e = Quic.PTOPeriodUncapped.PublicWords.mk f g h i j := by
    rw [ha,hb,hc,hd,he]
  exact pack _ _ _ _ _ _ _ _ _ _ space smooth variance delay count

theorem leaf_equal : LeafExpected := by
  intro c e ram s prior frame args memory
  let leaf := leafContext c e ram s frame args
  let dest := leafOutput c e ram s frame args
  obtain ⟨t, run, reference, normal, count⟩ := Quic.PTOPeriodUncapped.RISCV64.equal leaf dest
  obtain ⟨resume, status, keep⟩ := normal
  have words := leafWords c e ram s prior frame args memory
  have effect : t.mem = (calleeMemory c s).mem := by
    rw [reference]
    unfold Quic.PTOPeriodUncapped.RISCV64.storeReference calleeMemory ptoResult
    change (match (Quic.PTOPeriodUncapped.result
      (Quic.PTOPeriodUncapped.RISCV64.inputs leaf.toContext)).2 with
      | some p => (patchWord s (c.physical (slot c 6)) p).mem
      | none => s.mem) = _
    rw [words]
    have project (out : Option Word) :
        (match out with
        | some p => (patchWord s (c.physical (slot c 6)) p).mem
        | none => s.mem) =
        (match out with
        | some p => patchWord s (c.physical (slot c 6)) p
        | none => s).mem := by cases out <;> rfl
    exact project _
  have mirrored : Frame c (calleeMemory c s) := by
    unfold calleeMemory
    split
    · exact frameWord e frame _ _ (localSlot c 6 (by decide))
    · exact frame
  have normalize : Frame c t := by
    refine ⟨?_, ?_, ?_⟩
    · intro reg held
      have included : Quic.PTOPeriodUncapped.RISCV64.Preserved reg := by
        unfold Quic.PTOPeriodUncapped.RISCV64.Preserved
        simp only [preserved,ScratchRegister,not_or] at held
        rcases held.1 with ⟨hpc, hnext, _, _, _, h10, h11, _, h13, h14, h15, h16, _⟩
        exact ⟨hpc,hnext,h10,h11,h13,h14,h15,h16⟩
      exact (keep reg included).trans (frame.1 reg held)
    · intro i h
      rw [effect]
      exact mirrored.2.1 i h
    · intro i h
      rw [effect]
      exact mirrored.2.2 i h
  have regSP := (keep .x2 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide)).trans args.sp
  have regStatus := status.trans (congrArg (fun w => some (Quic.PTOPeriodUncapped.result w).1) words)
  exact ⟨leaf,t,rfl,rfl,rfl,rfl,rfl,rfl,words,run,count,resume,regSP,regStatus,effect,normalize⟩

end Quic.IdleReset.RISCV64

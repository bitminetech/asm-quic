import Expected.QuicSetLossTimerRFCRISCV64LookupRun
import Proofs.QuicSetLossTimerRFCRISCV64LookupPrepare
import Proofs.QuicSetLossTimerRFCRISCV64SpaceCall
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)
open Quic.Space.Registered Quic.Put24.Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem mappedBit (m : LinuxMapping) (p : Word) (n byte i : Nat)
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

theorem mappedWord (m : LinuxMapping) (p value : Word)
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

theorem Projects.word {m : LinuxMapping} {u s : RAMMachine} {v phys value : Word}
    (projection : Projects m u v phys) (written : u.mem = (patchWord s phys value).mem) :
    mappedBytes m v 8 = value := by
  apply mappedWord
  intro i hi
  have h := projection i hi
  rw [written,patchWord_byte _ _ _ i hi] at h
  exact Option.some.inj h.symm

theorem lookupWord {base sp phys index : Word} {s : RAMMachine} {probe : Bool}
    {leaf : Quic.Space.RISCV64.State}
    (setup : leaf.machine = afterCall base (lookupPrepared base probe s index sp phys)
      (lookupCallIndex probe))
    (projection : Projects leaf.context.mapping leaf.machine (sp + 48) phys) :
    mappedBytes leaf.context.mapping (sp + 48) 8 = index := by
  apply projection.word (s := stageAt (lookupMoved base probe s index) base (lookupStart probe + 4))
  rw [setup]
  rfl

theorem lookupAdmission {base sp physical index : Word} {s : RAMMachine} (probe : Bool)
    {load : Load .linuxRV} {leaf : Quic.Space.RISCV64.State}
    (valid : validIndex index)
    (dest : load.actualEntry = base - 5008)
    (site : load.actualCall = atOffset base (lookupStart probe + 8))
    (entered : leaf.machine = afterCall base (lookupPrepared base probe s index sp physical)
      (lookupCallIndex probe))
    (platform : LookupPlatform load leaf)
    (visible : mappedBytes leaf.context.mapping (sp + 48) 8 = index) :
    Quic.Space.RISCV64.Entry load leaf := by
  have pc := leaf.context.pc
  have lr := leaf.context.linkReg
  have arg := leaf.context.inputReg
  rw [← platform.initial,entered] at pc lr arg
  have target : leaf.context.p.pc = load.actualEntry := by
    apply Option.some.inj
    rw [← pc,dest]
    simp only [afterCall, read_put]
    cases probe <;> rw [BitVec.sub_eq_add_neg] <;> rfl
  have ret : leaf.context.p.target = load.actualCall + 4 := by
    apply Option.some.inj
    rw [← lr,site]
    simp (disch := decide) only [afterCall, read_put_other, read_put]
    cases probe <;> rfl
  have input : leaf.context.p.input = sp + 48 := by
    apply Option.some.inj
    rw [← arg]
    simp (disch := decide) only [afterCall,lookupPrepared,lookupInput,registerAt,stageAt,setPC,
      read_put_other, read_put]
  refine ⟨platform.initial,target,by rw [target]; exact platform.aligned,?_,ret,platform.linked⟩
  rw [input,visible]
  exact valid

theorem lookup_run_equal : LookupRunExpected := by
  intro mapping base sp physical index s probe load leaf off moved stored input prepared call
    atPC atSP atIndex moveGrant storeGrant inputGrant outputGrant ram alignment callGrant
    leafBase loadSite leafState admission inputWord
  obtain ⟨prepare, preparedPC, preparedInput, preparedOutput, preparedSP, preparedConn,
      preparedIndex, preparedMin, preparedMem⟩ :=
    lookup_prepare_equal mapping base sp physical index s probe atPC atSP atIndex moveGrant
      storeGrant inputGrant outputGrant ram alignment
  have callOffsetEq : callOffset call = off + 8 := by cases probe <;> rfl
  have calleeEq : base + calleeOffset call = base - 5008 := by
    cases probe <;> rw [BitVec.sub_eq_add_neg] <;> rfl
  have returnEq : base + BitVec.ofNat 64 (off + 8) + 4 = atOffset base (off + 12) := by
    cases probe <;> unfold atOffset <;> simp only [BitVec.add_assoc] <;> rfl
  have validCall : call.val < 2 := by cases probe <;> decide
  have callEntered := space_call_equal mapping base prepared call load leaf validCall
  simp only [callOffsetEq, calleeEq, returnEq] at callEntered
  obtain ⟨t, edge, fetched, resultOutput, returned, status, returnedPC⟩ := callEntered
    preparedPC callGrant.site.aligned callGrant.destination callGrant.site.compressed
    callGrant.stageCompressed callGrant.noLanding callGrant.site.fetched leafBase loadSite leafState admission
  have saved (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notLink : r ≠ .x1) :
      leaf.machine.regs.get? r = prepared.regs.get? r := by
    rw [leafState]
    simp only [afterCall, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext,
      read_put_other _ _ _ _ notLink]
  have inputEq : leaf.context.p.input = sp + 48 := by
    apply Option.some.inj
    have src := leaf.context.inputReg
    rw [← admission.initial] at src
    exact src.symm.trans ((saved .x10 (by decide) (by decide) (by decide)).trans preparedInput)
  have outputEq : leaf.context.p.output = sp + 56 := by
    apply Option.some.inj
    have dst := leaf.context.outputReg
    rw [← admission.initial] at dst
    exact dst.symm.trans ((saved .x11 (by decide) (by decide) (by decide)).trans preparedOutput)
  have stackEq : leaf.context.stack = sp := by
    apply Option.some.inj
    have stack := leaf.context.stackReg
    rw [← admission.initial] at stack
    exact stack.symm.trans ((saved .x2 (by decide) (by decide) (by decide)).trans preparedSP)
  have trace := fetched
  change Quic.Space.RISCV64.registered.fetched load leaf
    (Quic.Space.Registered.trace .linuxRV ⟨load.actualEntry, leaf.context.p.input,
      leaf.context.p.output, leaf.context.stack, load.actualCall + 4⟩) t at trace
  rw [leafBase, inputEq, outputEq, stackEq, loadSite] at trace
  have advance : atOffset base (off + 8) + 4 = atOffset base (off + 12) := returnEq
  rw [advance] at trace
  have nonvolatile (r : Register) (a : r ≠ .PC) (b : r ≠ .nextPC)
      (c : r ≠ .x10) (d : r ≠ .x12) (e : r ≠ .x1) :
      t.machine.regs.get? r = prepared.regs.get? r :=
    (returned.2 r a b c d).trans (saved r a b e)
  have store := resultOutput.1
  change t.machine.mem = (patchWord leaf.machine leaf.context.p.physical
    (Quic.Space.Registered.result (mappedBytes leaf.context.mapping leaf.context.p.input 8))).mem at store
  rw [inputEq, inputWord] at store
  have leafMem : leaf.machine.mem = (patchWord s physical index).mem := by
    rw [leafState]
    exact preparedMem
  have patchEq : (patchWord leaf.machine leaf.context.p.physical (result index)).mem =
      (patchWord (patchWord s physical index) leaf.context.p.physical (result index)).mem := by
    simp only [patchWord, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,
      List.foldl_nil, patchRAM, leafMem]
  have other : Unchanged leaf.machine t.machine := by
    intro reg outside
    apply returned.2
    all_goals intro eq; subst reg; exact outside (by decide)
  exact ⟨t, prepare.append edge, ⟨trace,other⟩, returnedPC, status,
    (nonvolatile .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedSP,
    (nonvolatile .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedConn,
    (nonvolatile .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedIndex,
    (nonvolatile .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans preparedMin,
    store.trans patchEq⟩

end Quic.SetLossTimer.RFC9002.RISCV64

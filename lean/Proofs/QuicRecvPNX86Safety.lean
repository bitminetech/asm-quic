import Proofs.QuicRecvPNX86HelperData

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

def writeSlots (g : Guest) : Update → Nat
  | .insert _ => min ((machineCount g).toNat+1) 12
  | _ => (machineCount g).toNat

private theorem lowerData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} (legal : (machineCount g).toNat ≤ 12) (idx : i < (machineCount g).toNat) :
    dataBounds (os := os) g true true (machineCount g).toNat
      (lowerEvents l.actualEntry (bodyStack g) (slot g i)) := by
  unfold lowerEvents
  bounds_vector
  · exact Or.inr (Or.inr (Or.inr (slotZeroFitFor loaded legal idx)))
  · exact asStackRead (bodyFit loaded (off := 8) (by decide))

private theorem checkData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} (legal : (machineCount g).toNat ≤ 12) (idx : i < (machineCount g).toNat) :
    dataBounds (os := os) g true true (machineCount g).toNat (checkEvents l.actualEntry (slot g i)) := by
  unfold checkEvents
  bounds_vector
  · exact Or.inr (Or.inr (Or.inr ⟨legal, slotZeroFitFor loaded legal idx⟩))
  · exact rangeRead loaded legal idx (h := 8) (by decide)

private theorem bodyData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {m : Mem} {u : Update} {es : List Access} {cs : List Call} (fr : FrameOnly g.machine s.mem)
    (legal : (machineCount g).toNat ≤ 12) (index : ActionBound (machineCount g).toNat u)
    (body : BodyMemory g l u s m es cs) :
    dataBounds (os := os) g true (!actionSeen u) (writeSlots g u) es := by
  cases body with
  | duplicate => simp [dataBounds]
  | lower i s =>
    change i < (machineCount g).toNat at index
    unfold lowerOnlyEvents
    apply dataAppend (lowerData loaded legal index)
    split
    · exact checkData loaded legal (by assumption)
    · simp [dataBounds]
  | raise i s =>
    change i < (machineCount g).toNat at index
    simp only [raiseEvents, actionSeen, Bool.not_false, writeSlots]
    bounds_vector
    exact Or.inr (Or.inr (Or.inr (slotFitFor loaded legal index (h := 8) (by decide))))
  | insert i pre args same space packet cursor stack site =>
    change i ≤ (machineCount g).toNat at index
    simp only [actionSeen, Bool.not_false, writeSlots]
    apply dataAppend
    · unfold prepareInsertEvents
      split <;> bounds_vector
      · exact asStackRead (bodyFit loaded (off := 8) (by decide))
      · exact asStackRead (bodyFit loaded (off := 16) (by decide))
    · unfold insertCallEvents
      refine dataAppend (dataAppend ?_ ?_) ?_
      · unfold insertArgumentsEvents
        bounds_vector
        · exact Or.inl (bodyFit loaded (off := 16) (by decide))
        · exact Or.inl (bodyFit loaded (off := 24) (by decide))
      · bounds_vector
        rw [← zeroAddress (frame g.machine)]
        exact Or.inl (localFit loaded (off := 0) (by decide))
      · let t := insertLinked g l args
        have sp : t.regs.rsp = frame g.machine := by
          change args.regs.rsp - 8 = _
          rw [stack, bodyStackBottom]
        have ct : Quic.RangeInsert.X86_64.count t = machineCount g := by
          change t.mem.readSize .q (args.regs.r12+72) = _
          rw [space]
          exact countOfFrame loaded (insertFrame loaded (same.symm ▸ fr) stack)
        have idx : (Quic.RangeInsert.X86_64.index t).toNat = i := by
          rw [(insertWords loaded (l := l) stack).1, cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have base : t.regs.rdi = g.layout.space.base := space
        have within : (Quic.RangeInsert.X86_64.index t).toNat ≤ (machineCount g).toNat := by rw [idx]; exact index
        exact Insert.helperData loaded (s := t) (base := Linked.insertEntry l) base sp rfl rfl ct legal within
  | bridge i pre stack site =>
    change i+1 < (machineCount g).toNat at index
    simp only [bridgeBodyEvents, actionSeen, Bool.not_false, writeSlots]
    apply dataAppend (dataAppend (lowerData loaded legal (by omega)) (checkData loaded legal index))
    unfold removeCallEvents
    refine dataAppend (dataAppend (dataAppend ?_ ?_) ?_) ?_
    · unfold bridgeArgumentsEvents
      bounds_vector
      · exact Or.inr (Or.inr (Or.inr (slotZeroFitFor loaded legal (by omega))))
      · exact Or.inl (bodyFit loaded (off := 24) (by decide))
    · bounds_vector
      rw [← zeroAddress (frame g.machine)]
      exact Or.inl (localFit loaded (off := 0) (by decide))
    · let t := removeLinked g l i s
      have sp : t.regs.rsp = frame g.machine := by
        change s.regs.rsp - 8 = _
        rw [stack, bodyStackBottom]
      obtain ⟨ct, idx⟩ := bridgeWords loaded (l := l) (i := i) stack (by omega) fr
      have idxNat : (Quic.RangeRemove.X86_64.index t).toNat = i+1 := by
        rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have within : (Quic.RangeRemove.X86_64.index t).toNat < (machineCount g).toNat := by rw [idxNat]; exact index
      exact Remove.helperData loaded (s := t) (base := Linked.removeEntry l) rfl sp rfl ct legal within
    · bounds_vector


theorem resultData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {es cs t} (result : ResultMemory l g es cs t) :
    if (machineCount g).toNat ≤ 12 then
      dataBounds (os := os) g true (!actionSeen (bodyAction g)) (writeSlots g (bodyAction g)) es
    else dataBounds (os := os) g false false 0 es := by
  cases result with
  | rejected count =>
    rw [if_neg (Nat.not_le.mpr count)]
    refine dataAppend (dataAppend (countData loaded _ _ _) ?_) (exitData loaded _ _ _)
    unfold rejectedEvents
    bounds_vector
  | recorded legal prep body =>
    rw [if_pos legal]
    refine dataAppend (dataAppend (dataAppend (dataAppend (startData loaded _ _ _) ?_) ?_) ?_)
      (exitData loaded _ _ _)
    · exact scanData loaded _ _ _ legal 0 _ (by omega)
    · exact bodyData loaded prep legal (actionBound g) body
    · exact publishData loaded _ _ _

theorem writeSlotsBound (g : Guest) (legal : (machineCount g).toNat ≤ 12) :
    ∀ u, writeSlots g u ≤ 12 := by
  intro u
  cases u <;> simp only [writeSlots] <;> omega

private theorem writePermitted {os : OS} {g : Guest} {publish mutate : Bool} {slots : Nat}
    (size : slots ≤ 12) (e : Access) (fit : dataWrite (os := os) g publish mutate slots e.write) :
    match e.write with
    | none => True
    | some (a,n) => Fits (localStack os.profile g.machine.regs.rsp) a n ∨ Fits g.layout.seenRegion a n ∨
        Fits (countRegion g.layout) a n ∨ Fits (rangeRegion g.layout capacity) a n := by
  cases eq : e.write with
  | none => trivial
  | some x =>
    obtain ⟨a,n⟩ := x
    unfold dataWrite at fit
    rw [eq] at fit
    rcases fit with stack | ⟨_,seen⟩ | ⟨_, count | range⟩
    · exact Or.inl stack
    · exact Or.inr (Or.inl seen)
    · exact Or.inr (Or.inr (Or.inl count))
    · exact Or.inr (Or.inr (Or.inr ⟨range.1, Nat.le_trans range.2 (by
        change (rangeRegion g.layout slots).base.toNat + 16*slots ≤ (rangeRegion g.layout slots).base.toNat + 16*capacity
        have cap : capacity = 12 := rfl
        omega)⟩))

theorem executionSafety (os : OS) : Safe (model os) := by
  intro l g es cs t loaded run
  obtain ⟨actualEvents, _, _, actual, _, result, _, _⟩ := executeReceiver loaded
  have same := (deterministic run.2.2 actual).1
  have data := resultData loaded ((same.symm) ▸ result)
  have fetch := executionFetchBounds loaded run.2.2
  refine ⟨loaded.borrow, ?_, executionStable run⟩
  intro e member
  refine ⟨fetch e member, ?_, ?_⟩
  · have reads : dataRead (os := os) g e.read := by
      split at data <;> exact (data e member).1
    cases eq : e.read with
    | none => trivial
    | some x =>
      obtain ⟨a,n⟩ := x
      change Fits (stackRegion os.profile g.machine.regs.rsp) a n ∨ Fits g.layout.packetRegion a n ∨
        Fits (countRegion g.layout) a n ∨ ((view (model os) g).count ≤ capacity ∧
          Fits (rangeRegion g.layout (view (model os) g).count) a n)
      rw [show (view (model os) g).count = (machineCount g).toNat from actionCount loaded]
      simpa only [dataRead, eq] using reads
  · split at data
    · rename_i legal
      exact writePermitted (writeSlotsBound g legal _) e (data e member).2
    · exact writePermitted (by decide : 0 ≤ 12) e (data e member).2

end Quic.RecvPN.X86_64

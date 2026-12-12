import Proofs.QuicStreamCreditRISCV64Run

noncomputable section
namespace Quic.StreamCredit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem mappedBytes_eq {f g : LinuxMapping} (a : Baseline.Address) (n : Nat)
    (same : ∀ j < n, f.byteAt (address a j) = g.byteAt (address a j)) :
    mappedBytes f a n = mappedBytes g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simpa [mappedBytes, address] using same 0 (by decide)
    | succ n =>
      simp only [mappedBytes]
      have lower : f.byteAt a = g.byteAt a := by simpa [address] using same 0 (by omega)
      rw [lower, ih (a+1#64)]
      intro j hj
      have eq : address (a+1#64) j = address a (j+1) := by
        unfold address
        rw [BitVec.ofNat_add]
        change a + 1 + BitVec.ofNat 64 j = a + (BitVec.ofNat 64 j + 1)
        bv_omega
      rw [eq]
      exact same (j+1) (by omega)

theorem mappedBytes_of_word (f : LinuxMapping) (a : Baseline.Address) (v : Word)
    (bytes : ∀ j < 8, f.byteAt (address a j) = (v >>> (8 * j)).setWidth 8) :
    mappedBytes f a 8 = v := by
  have data (j : Nat) (h : j < 8) :
      f.byteAt (a + BitVec.ofNat 64 j) = v.extractLsb' (8*j) 8 := by
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
    exact bytes j h
  change mappedBytes f a 8 = v
  simp only [mappedBytes, BitVec.add_assoc]
  have a0 : f.byteAt a = v.extractLsb' 0 8 := by simpa using data 0 (by decide)
  have a1 : f.byteAt (a+1#64) = v.extractLsb' 8 8 := data 1 (by decide)
  have a2 : f.byteAt (a+2#64) = v.extractLsb' 16 8 := data 2 (by decide)
  have a3 : f.byteAt (a+3#64) = v.extractLsb' 24 8 := data 3 (by decide)
  have a4 : f.byteAt (a+4#64) = v.extractLsb' 32 8 := data 4 (by decide)
  have a5 : f.byteAt (a+5#64) = v.extractLsb' 40 8 := data 5 (by decide)
  have a6 : f.byteAt (a+6#64) = v.extractLsb' 48 8 := data 6 (by decide)
  have a7 : f.byteAt (a+7#64) = v.extractLsb' 56 8 := data 7 (by decide)
  simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide,
    show 1#64 + 3#64 = 4#64 by decide, show 1#64 + 4#64 = 5#64 by decide,
    show 1#64 + 5#64 = 6#64 by decide, show 1#64 + 6#64 = 7#64 by decide,
    a0, a1, a2, a3, a4, a5, a6, a7]
  bv_normalize

def resultWord (s : Guest) (m : RAMMachine) (p : Baseline.Address) : Word :=
  word {s with machine := m} p

theorem resultWord_mem {s : Guest} {m n : RAMMachine} (h : m.mem = n.mem) (p : Baseline.Address) :
    resultWord s m p = resultWord s n p := by
  unfold resultWord word
  apply mappedBytes_eq
  intro j hj
  change (m.mem[_]?).getD 0 = (n.mem[_]?).getD 0
  rw [h]

theorem inputWord {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (p : Baseline.Address) (hp : p ∈ readAddresses s.buffers) :
    resultWord s s.machine p = mappedBytes s.mapping p 8 := by
  unfold resultWord word
  exact mappedBytes_eq p 8 (fun j hj => (e.mappingRead p hp j hj).symm)

theorem result_after_patch_other {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (p v a : Word) (which : p ∈ writeAddresses s.buffers)
    (out : ∀ j < 8, ¬ (Region.mk p 8).Contains (address a j)) :
    resultWord s (patch s m p v) a = resultWord s m a := by
  unfold resultWord word
  apply mappedBytes_eq
  intro j hj
  exact congrArg (·.getD 0) (patch_outside e m p v (address a j) which (out j hj))

theorem result_after_patch_same {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (p v : Word) (which : p ∈ writeAddresses s.buffers) :
    resultWord s (patch s m p v) p = v := by
  apply mappedBytes_of_word
  intro j hj
  change ((patch s m p v).mem[(s.physicalAt (address p j)).toNat]?).getD 0 = _
  rw [e.physicalWrite p which j hj]
  have eq := patchWord_byte m (s.physicalAt p) v j hj
  change ((patchWord m (s.physicalAt p) v).mem[(s.physicalAt p + BitVec.ofNat 64 j).toNat]?).getD 0 = _
  rw [eq]
  rfl

def stateCredit (s : Guest) (m : RAMMachine) (d : Side) : Credit :=
  ⟨resultWord s m (d.doneAddress s.buffers), resultWord s m (d.maxAddress s.buffers),
    resultWord s m (d.flagAddress s.buffers)⟩

theorem inputCredit {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (d : Side) :
    stateCredit s s.machine d = d.credit s := by
  unfold stateCredit Side.credit
  rw [inputWord e _ (doneReadable d _), inputWord e _ (writeInRead _ _ (maxWritable d _)),
    inputWord e _ (writeInRead _ _ (flagWritable d _))]

theorem stageResult_other {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (d : Side) (m : RAMMachine) (a : Baseline.Address)
    (max : ∀ j < 8, ¬ (Region.mk (d.maxAddress s.buffers) 8).Contains (address a j))
    (flags : ∀ j < 8, ¬ (Region.mk (d.flagAddress s.buffers) 8).Contains (address a j)) :
    resultWord s (d.stageMemory s m) a = resultWord s m a := by
  unfold Side.stageMemory
  split
  · unfold Side.commitMemory
    rw [result_after_patch_other e _ _ _ _ (flagWritable d _) flags,
      result_after_patch_other e _ _ _ _ (maxWritable d _) max]
  · rfl

theorem stageResult {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (d : Side) (m : RAMMachine) (input : stateCredit s m d = d.credit s)
    (win : (d.window s).toNat < 2^60) (valid : validCredit (d.credit s)) :
    stateCredit s (d.stageMemory s m) d = replenish (d.window s) d.flag (d.credit s) := by
  rw [replenish_eq _ _ _ win valid]
  by_cases raised : Raises (d.window s) (d.credit s)
  · simp only [Side.stageMemory, if_pos raised, if_pos (show _ ∧ _ from raised), stateCredit, Side.commitMemory]
    have keepMax : ∀ j < 8, ¬ (Region.mk (d.flagAddress s.buffers) 8).Contains
        (address (d.maxAddress s.buffers) j) := maxApartFlag e.geometry d
    have keepDoneF : ∀ j < 8, ¬ (Region.mk (d.flagAddress s.buffers) 8).Contains
        (address (d.doneAddress s.buffers) j) := doneApartFlag e.geometry d
    have keepDoneM : ∀ j < 8, ¬ (Region.mk (d.maxAddress s.buffers) 8).Contains
        (address (d.doneAddress s.buffers) j) := doneApartMax e.geometry d
    rw [result_after_patch_same e _ _ _ (flagWritable d _),
      result_after_patch_other e _ _ _ _ (flagWritable d _) keepMax,
      result_after_patch_same e _ _ _ (maxWritable d _),
      result_after_patch_other e _ _ _ _ (flagWritable d _) keepDoneF,
      result_after_patch_other e _ _ _ _ (maxWritable d _) keepDoneM]
    exact congrArg (fun c : Word => (⟨c, candidate (d.window s) (d.credit s), (d.credit s).flags ||| d.flag⟩ : Credit))
      (congrArg Credit.consumed input)
  · rw [if_neg (show ¬ (_ ∧ _) from raised)]
    simpa only [Side.stageMemory, if_neg raised] using input

theorem streamResult_other {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (a : Baseline.Address)
    (max : ∀ j < 8, ¬ (Region.mk (Side.stream.maxAddress s.buffers) 8).Contains (address a j))
    (flags : ∀ j < 8, ¬ (Region.mk (Side.stream.flagAddress s.buffers) 8).Contains (address a j)) :
    resultWord s (streamMemory l s) a = resultWord s s.machine a := by
  unfold streamMemory
  split
  · exact stageResult_other e _ _ _ max flags
  · rfl

theorem connWord_same {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (i : Nat)
    (fit : i+8 ≤ connectionSize) :
    resultWord s (streamMemory l s) (address s.buffers.connection i) =
      resultWord s s.machine (address s.buffers.connection i) := by
  apply streamResult_other e
  · exact word_apart e.geometry.connectionValid e.geometry.streamValid (connection_stream e.geometry)
      fit (show streamMaxOffset+8 ≤ streamSize by decide)
  · exact word_apart e.geometry.connectionValid e.geometry.streamValid (connection_stream e.geometry)
      fit (show streamFlagsOffset+8 ≤ streamSize by decide)

theorem streamWord_same {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (i : Nat)
    (fit : i+8 ≤ streamSize) :
    resultWord s (finalMemory l s) (address s.buffers.stream i) =
      resultWord s (streamMemory l s) (address s.buffers.stream i) := by
  apply stageResult_other e
  · exact word_apart e.geometry.streamValid e.geometry.connectionValid (stream_connection e.geometry)
      fit (show connectionMaxOffset+8 ≤ connectionSize by decide)
  · exact word_apart e.geometry.streamValid e.geometry.connectionValid (stream_connection e.geometry)
      fit (show connectionFlagsOffset+8 ≤ connectionSize by decide)

theorem finalMemory_agrees {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    let p := publicKey l s
    readState (resultWord s (finalMemory l s)) p.buffers = reference p.windows p.state := by
  intro p
  have finalSame : resultWord s (streamMemory l s) (address s.buffers.stream streamFinalOffset) =
      p.state.streamFinal := by
    rw [streamResult_other e]
    · exact inputWord e _ (by simp [readAddresses])
    · exact same_word_apart e.geometry.streamValid
        (show streamFinalOffset+8 ≤ streamSize by decide) (show streamMaxOffset+8 ≤ streamSize by decide) (by decide)
    · exact same_word_apart e.geometry.streamValid
        (show streamFinalOffset+8 ≤ streamSize by decide) (show streamFlagsOffset+8 ≤ streamSize by decide) (by decide)
  have streamCredit : stateCredit s (finalMemory l s) .stream = (reference p.windows p.state).stream := by
    have kept : stateCredit s (finalMemory l s) .stream = stateCredit s (streamMemory l s) .stream := by
      change (⟨resultWord s (finalMemory l s) (address s.buffers.stream streamDoneOffset),
        resultWord s (finalMemory l s) (address s.buffers.stream streamMaxOffset),
        resultWord s (finalMemory l s) (address s.buffers.stream streamFlagsOffset)⟩ : Credit) = _
      rw [streamWord_same e streamDoneOffset (by decide), streamWord_same e streamMaxOffset (by decide),
        streamWord_same e streamFlagsOffset (by decide)]
      rfl
    rw [kept]
    have streamMem : streamMemory l s =
        if streamOpen p.state then Side.stream.stageMemory s s.machine else s.machine := rfl
    rw [streamMem]
    by_cases opened : streamOpen p.state
    · simp only [reference, if_pos opened]
      exact stageResult e _ _ (inputCredit e _) e.geometry.creditValid.1 e.geometry.creditValid.2.2.1
    · simp only [reference, if_neg opened]
      exact inputCredit e _
  have inputConn : stateCredit s (streamMemory l s) .connection = Side.connection.credit s := by
    change (⟨resultWord s (streamMemory l s) (address s.buffers.connection connectionDoneOffset),
      resultWord s (streamMemory l s) (address s.buffers.connection connectionMaxOffset),
      resultWord s (streamMemory l s) (address s.buffers.connection connectionFlagsOffset)⟩ : Credit) = _
    rw [connWord_same e connectionDoneOffset (by decide), connWord_same e connectionMaxOffset (by decide),
      connWord_same e connectionFlagsOffset (by decide)]
    rw [← inputCredit e Side.connection]
    rfl
  have connCredit : stateCredit s (finalMemory l s) .connection = (reference p.windows p.state).connection :=
    stageResult e _ _ inputConn e.geometry.creditValid.2.1 e.geometry.creditValid.2.2.2
  change (⟨stateCredit s (finalMemory l s) .stream,
    resultWord s (finalMemory l s) (address s.buffers.stream streamFinalOffset),
    stateCredit s (finalMemory l s) .connection⟩ : Quic.StreamCredit.State) = _
  rw [streamCredit, connCredit, streamWord_same e _ (by decide), finalSame]
  change _ = { p.state with
    stream := (reference p.windows p.state).stream
    connection := (reference p.windows p.state).connection }
  cases p.state
  rfl

theorem stage_byte {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (d : Side) (m : RAMMachine)
    (a : Baseline.Address) (out : ∀ r ∈ mutableWords (publicKey l s), ¬ r.Contains a) :
    byte {s with machine := d.stageMemory s m} a = byte {s with machine := m} a := by
  have outside p (fit : p ∈ writeAddresses s.buffers) : ¬ (Region.mk p 8).Contains a :=
    out _ (List.mem_map.mpr ⟨p, fit, rfl⟩)
  unfold Side.stageMemory
  split
  · unfold Side.commitMemory
    unfold byte
    apply congrArg (fun v : Option (BitVec 8) => v.getD 0)
    exact (patch_outside e _ _ _ _ (flagWritable d _) (outside _ (flagWritable d _))).trans
      (patch_outside e _ _ _ _ (maxWritable d _) (outside _ (maxWritable d _)))
  · rfl

theorem finalMemory_frame {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (a : Baseline.Address) (out : ∀ r ∈ mutableWords (publicKey l s), ¬ r.Contains a) :
    byte {s with machine := finalMemory l s} a = byte s a := by
  unfold finalMemory
  rw [stage_byte e _ _ _ out]
  unfold streamMemory
  split
  · exact stage_byte e _ _ _ out
  · rfl

end Quic.StreamCredit.RISCV64

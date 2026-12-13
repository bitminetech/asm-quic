import Proofs.QuicCertMessageRISCV64Output
import Proofs.QuicCertMessageRISCV64Finish
import Proofs.QuicCertMessageRISCV64Header

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def trace (k : Public) : List Access :=
  validation k ++ if successful k then
    headerTrace k ++ copyTrace k k.count ++ tailTrace k
  else failureTrace k

structure Execution (l : Load .linuxRV) (s : Guest) where
  terminal : Guest
  ran : Executes (trace (key l s)) s.machine terminal.machine
  pc : terminal.machine.regs.get? .PC = some (continuation l)
  metadata : {terminal with machine := s.machine} = s
  status : machine.status terminal = BitVec.ofNat 64 (expectedStatus (key l s))
  abi : machine.abi l s terminal
  result : OutputAgrees machine (key l s) s terminal
  frame : Frame machine (key l s) s terminal
  rollback : ¬ successful (key l s) → terminal.machine.mem = s.machine.mem

private theorem fromSuccess {l s} (h : Loaded l s) (ok : successful (key l s))
    {a initial copied t : RAMMachine}
    (initialMem : initial.mem = (headerMemory s (key l s) a (BitVec.ofNat 64 (key l s).count)).mem)
    (aMem : a.mem = s.machine.mem)
    (copiedMem : copied.mem = (copyMem (key l s) s initial (key l s).count).mem)
    (terminalMem : t.mem = (tailMemory s (key l s) copied).mem) :
    OutputAgrees machine (key l s) s {s with machine := t} ∧
    (∀ q, ¬ (writtenRegion (key l s)).Contains q → ¬ (outputRegion (key l s)).Contains q →
      liveByte s t q = liveByte s s.machine q) := by
  let k := key l s
  let d := output k
  let n := k.count
  let aTail := address d (11+n)
  let bTail := address d (12+n)
  let pref := headerMemory s k a (BitVec.ofNat 64 n)
  let body := copyMem k s initial n
  let last := tailMemory s k copied
  have length : size k = 13 + n := rfl
  have rawLength : size (key l s) = 13 + n := rfl
  have rawCount : (key l s).count = n := rfl
  have fits (i : Nat) (hi : i < size k) : (outputRegion k).Contains (address d i) :=
    inside_offset (output_valid h.geometry ok) (by rwa [output_size ok])
  have outWritten (i : Nat) (hi : i < size k) : ¬ (writtenRegion k).Contains (address d i) :=
    h.geometry.outputsSeparate _ (output_contains h.geometry ok (fits i hi))
  have safeTail (i : Nat) (hi : i < 11+n) : liveByte s t (address d i) = liveByte s copied (address d i) :=
    (liveExt s terminalMem _).trans (tailOutside h ok copied _ (outWritten i (by omega))
      (outputDistinct h ok (by omega) (by omega) (by omega))
      (outputDistinct h ok (by omega) (by omega) (by omega)))
  have word : mappedBytes (view s t) k.written 8 = BitVec.ofNat 64 (size k) :=
    (wordExt s terminalMem _).trans (lenWordRead h _ _)
  have headerData : snapshot (liveByte s t) d 11 = header n := by
    refine (snapshot_eq_of_bytes d d 11 _ (liveByte s pref) ?_).trans (headerBytes h ok a)
    intro i hi
    rw [show atOffset d i = address d i from rfl, safeTail i (by omega), liveExt s copiedMem]
    exact (preserveCopy h ok initial n (Nat.le_refl _) _ (fun j hj =>
      outputDistinct h ok (by omega) (by omega) (by omega))).trans (liveExt s initialMem _)
  have bodyData : snapshot (liveByte s t) (address d 11) n = content machine k s := by
    unfold content
    rw [input_size ok]
    apply snapshot_eq_of_bytes
    intro i hi
    rw [offset_add]
    exact (safeTail (11 + i) (by omega)).trans ((liveExt s copiedMem _).trans
      (copiedByte h ok initial n (Nat.le_refl _) i hi))
  have aRead : liveByte s t aTail = 0 := by
    rw [liveExt s terminalMem, tailMemory, lenWordOther h _ _ _ (outWritten (11+n) (by omega))]
    rw [readByteWrite h _ _ _ _ (outputWritable h ok (12+n) (by omega)),
      if_neg (outputDistinct h ok (by omega) (by omega) (by omega)),
      readByteWrite h _ _ _ _ (outputWritable h ok (11+n) (by omega)), if_pos rfl]
  have bRead : liveByte s t bTail = 0 := by
    rw [liveExt s terminalMem, tailMemory, lenWordOther h _ _ _ (outWritten (12+n) (by omega))]
    rw [readByteWrite h _ _ _ _ (outputWritable h ok (12+n) (by omega)), if_pos rfl]
  have tailData : snapshot (liveByte s t) aTail 2 = [0,0] := by
    change [UInt8.ofBitVec (liveByte s t (address aTail 0)),
      UInt8.ofBitVec (liveByte s t (address aTail 1))] = _
    have next : address aTail 1 = bTail := by
      change atOffset (atOffset d (11+n)) 1 = atOffset d (12+n)
      rw [offset_add, show 11+n+1=12+n by omega]
    rw [addrZero, next, aRead, bRead]
    rfl
  refine ⟨@output_of_chunks _ machine k s {s with machine := t} ok word headerData bodyData tailData, ?_⟩
  intro q outW outD
  have noD (i : Nat) (hi : i < size k) : q ≠ address d i :=
    fun eq => outD (eq ▸ fits i hi)
  rw [liveExt s terminalMem, tailOutside h ok copied q outW (noD _ (by omega)) (noD _ (by omega)),
    liveExt s copiedMem, preserveCopy h ok initial n (Nat.le_refl _) q (fun i hi => noD _ (by omega)),
    liveExt s initialMem, headerOutside h ok a _ q (fun i hi => noD i (by omega)), liveExt s aMem]

theorem execute {l s} (h : Loaded l s) : Nonempty (Execution l s) := by
  let k := key l s
  obtain ⟨a, ran, validated⟩ := validate h
  by_cases ok : successful k
  · obtain ⟨b, header, copiedStart, headerMem⟩ := emitHeader h validated ok
    obtain ⟨c, payload, copied, copiedMem⟩ := copyLoop h b ok copiedStart rfl k.count (Nat.le_refl _)
    obtain ⟨t, tail, terminal, tMem⟩ := finishSuccess h ok copied
    obtain ⟨result, outside⟩ := fromSuccess h ok headerMem validated.memory copiedMem tMem
    have finalTrace : Executes (trace k) s.machine t := by
      simpa only [trace, if_pos ok] using ran.append ((header.append payload).append tail)
    let target : Guest := {s with machine := t}
    have fr : frame s target := ⟨terminal.frame.1, terminal.frame.2, rfl⟩
    have status : machine.status target = BitVec.ofNat 64 (expectedStatus k) := by
      change reg t .x10 = _
      simp [reg, terminal.status] <;> rfl
    exact ⟨⟨target, finalTrace, terminal.pc, rfl, status, ⟨terminal.pc, terminal.next, fr⟩,
      result, ⟨fr, outside⟩, fun no => (no ok).elim⟩⟩
  · obtain ⟨t, fail, terminal, tMem⟩ := finishFailure h ok validated
    have finalTrace : Executes (trace k) s.machine t := by
      simpa only [trace, if_neg ok] using ran.append fail
    let target : Guest := {s with machine := t}
    have same := tMem.trans validated.memory
    have fr : frame s target := ⟨terminal.frame.1, terminal.frame.2, rfl⟩
    have status : machine.status target = BitVec.ofNat 64 (expectedStatus k) := by
      change reg t .x10 = _
      simp [reg, terminal.status] <;> rfl
    exact ⟨⟨target, finalTrace, terminal.pc, rfl, status, ⟨terminal.pc, terminal.next, fr⟩,
      fun yes => (ok yes).elim, ⟨fr, fun q _ _ => liveExt s same q⟩, fun _ => same⟩⟩

end Quic.CertMessage.RISCV64

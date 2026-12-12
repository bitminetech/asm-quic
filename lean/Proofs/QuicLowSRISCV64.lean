import Proofs.QuicLowSBaseline
import Proofs.QuicLowSRISCV64Prefix
import Proofs.QuicLowSRISCV64CompareLoop
import Proofs.QuicLowSRISCV64SubLoop
import Proofs.QuicLowSRISCV64Trace

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

namespace Quic.LowS.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM
open EthLib.Base.ByteOrder
open EthLib.Cryptography.Secp256k1 (Fn)
open Quic.Put24.Contract (Load)

def Guest.withRAM (s : Guest) (t : RAMMachine) : Guest := {s with machine := t}

structure Verified (l : Load .linuxRV) (s : Guest) (u : RAMMachine) : Prop where
  run : Executes (traceRoute (key l s)) s.machine u
  returned : u.regs.get? .PC = some (callReturn l)
  status : u.regs.get? .x10 = some (reference (key l s).bytes).1
  bytes : snapshot (before (s.withRAM u)) s.buffer = (reference (key l s).bytes).2
  outside : ∀ a, ¬ (region s.buffer 32).Contains a → before (s.withRAM u) a = before s a
  frame : ProtectedFrame s.footprint s.machine u
  rollback : (reference (key l s).bytes).1 ≠ 0 → before (s.withRAM u) = before s

private theorem preserveAll {s : Guest} {t : RAMMachine} (f : ProtectedFrame fullRAM s.machine t) :
    before (s.withRAM t) = before s := by
  funext a
  unfold before Guest.withRAM
  rw [← f.2 (s.physicalAt a).toNat trivial]

private theorem preserveMem {s : Guest} {t u : RAMMachine} (same : u.mem = t.mem) :
    before (s.withRAM u) = before (s.withRAM t) := by
  funext a
  unfold before Guest.withRAM
  rw [same]

private theorem finishPlain {l s} (h : Loaded l s) {t : RAMMachine} {events : List Access}
    (run : Executes events s.machine t) (f : ProtectedFrame fullRAM s.machine t) (ok : Bool)
    (atFinish : t.regs.get? .PC = some (address l.actualEntry (finishSite ok)))
    (route : traceRoute (key l s) = events ++ finishEvents (key l s) ok)
    (spec : reference (key l s).bytes = (finishStatus ok, (key l s).bytes)) :
    ∃ u, Verified l s u := by
  obtain ⟨u, done, returned, status, mem, frame⟩ :=
    finishRun h ok ⟨f.1, fun p _ => f.2 p trivial⟩ atFinish
  have frameMem := (preserveMem (s := s) mem).trans (preserveAll f)
  refine ⟨u, ?_, returned, ?_, ?_, fun a _ => congrFun frameMem a, frame, fun _ => frameMem⟩
  · rw [route]
    exact run.append done
  · rw [spec]
    exact status
  · rw [spec, frameMem]
    rfl

private theorem snapshotListOfReads (read : Address → BitVec 8) (a : Address)
    (bytes : List UInt8) (count : bytes.length = 32)
    (reads : ∀ i < 32, read (address a i) = bytes[i]!.toBitVec) :
    (snapshot read a).toList = bytes := by
  apply List.ext_getElem
  · simp [count]
  · intro i ha hb
    have h32 : i < 32 := count ▸ hb
    have write := reads i h32
    rw [getElem!_pos bytes i hb] at write
    exact UInt8.eq_of_toBitVec_eq ((snapshotRead read a i ha).trans write)

private theorem subOutput {l s} (u : RAMMachine)
    (low : ofBE (key l s).bytes.toList < Fn.modulus)
    (reads : ∀ j < 32, machineByte s u (address s.buffer j) =
      (subtractDigits (key l s) 32 false).2[j]!.toBitVec) :
    snapshot (before (s.withRAM u)) s.buffer =
      toBE 32 (Fn.modulus - ofBE (key l s).bytes.toList) := by
  let p := key l s
  change ofBE p.bytes.toList < Fn.modulus at low
  let out := subtractDigits p 32 false
  let rs := snapshot (before (s.withRAM u)) s.buffer
  have olen : out.2.length = 32 := subtractDigits_length p 32 false
  have vector : rs.toList = out.2 :=
    snapshotListOfReads (before (s.withRAM u)) s.buffer out.2 olen reads
  have bal := subtractDigits_value p 32 (by decide) false
  have bp : p.bytes.toList.take 32 = p.bytes.toList :=
    List.take_of_length_le (by simp)
  have bt : Comparison.order.tableList.take 32 = Comparison.order.tableList :=
    List.take_of_length_le (by simp [tableLength])
  change ofBE out.2 + ofBE (p.bytes.toList.take 32) + 0 =
    ofBE (Comparison.order.tableList.take 32) + 256 ^ 32 * out.1.toNat at bal
  rw [bp, bt, show ofBE Comparison.order.tableList = Fn.modulus from orderTable_value] at bal
  have lim := ofBE_lt out.2
  rw [olen] at lim
  have meaningful : ofBE out.2 = Fn.modulus - ofBE p.bytes.toList := by
    cases v : out.1 <;> simp [v] at bal <;> omega
  rw [← meaningful, ← vector, encode_decode]

private theorem referenceReject (bytes : Vector UInt8 32)
    (bad : ofBE bytes.toList = 0 ∨ Fn.modulus ≤ ofBE bytes.toList) :
    reference bytes = (finishStatus false, bytes) := by
  rw [reference_bytes, required_rejects.mpr bad]
  rfl

private theorem referenceKeep (bytes : Vector UInt8 32) (valid : ofBE bytes.toList ≠ 0)
    (low : ofBE bytes.toList ≤ Fn.modulus / 2) :
    reference bytes = (finishStatus true, bytes) := by
  have modulus : Fn.modulus / 2 < Fn.modulus := by decide +kernel
  have range : ¬ (ofBE bytes.toList = 0 ∨ Fn.modulus ≤ ofBE bytes.toList) := by omega
  rw [reference_bytes, required, if_neg range, if_pos low]
  exact congrArg (fun v => (0#64, v)) (encode_decode bytes)

private theorem referenceSubtract (bytes : Vector UInt8 32)
    (high : ¬ ofBE bytes.toList ≤ Fn.modulus / 2) (below : ofBE bytes.toList < Fn.modulus) :
    reference bytes = (0, toBE 32 (Fn.modulus - ofBE bytes.toList)) := by
  have range : ¬ (ofBE bytes.toList = 0 ∨ Fn.modulus ≤ ofBE bytes.toList) := by omega
  rw [reference_bytes, required, if_neg range, if_neg high]

private theorem verify {l s} (h : Loaded l s) : ∃ u, Verified l s u := by
  let p := key l s
  let x := ofBE p.bytes.toList
  obtain ⟨a, begin, start, buf, init⟩ := prefixSelect h
  by_cases zero : x = 0
  · have fail : reference p.bytes = (finishStatus false, p.bytes) := referenceReject _ (.inl zero)
    exact finishPlain h begin init false (by simpa only [p, x, zero, if_true, finishSite] using start)
      (by simp only [traceRoute, show ofBE (key l s).bytes.toList = 0 from zero, if_true]) fail
  have aPC : a.regs.get? .PC = some (address l.actualEntry Comparison.half.setup) := by
    simpa only [p, x, show ofBE (key l s).bytes.toList ≠ 0 from zero, if_false, Comparison.setup] using start
  obtain ⟨b, setupH, halfStart⟩ := comparisonSetup h init aPC buf (by intro bad; cases bad)
  obtain ⟨c, halfWalk, halfPC, cBuf, _, cSize, halfFrame⟩ := compareRun h 32 0 rfl halfStart
  have hcmp : compareResult p .half 0 32 = compare x (Fn.modulus / 2) :=
    (compareResult_value p .half).trans (congrArg (compare x) halfTable_value)
  change c.regs.get? .PC = some (address l.actualEntry
    (Comparison.half.endpoint (compareResult p .half 0 32))) at halfPC
  rw [hcmp] at halfPC
  have throughHalf := (begin.append setupH).append halfWalk
  by_cases low : x ≤ Fn.modulus / 2
  · have pass : reference p.bytes = (finishStatus true, p.bytes) := referenceKeep _ zero low
    have pc : c.regs.get? .PC = some (address l.actualEntry (finishSite true)) := by
      by_cases lt : x < Fn.modulus / 2
      · rw [Nat.compare_eq_lt.mpr lt] at halfPC
        exact halfPC
      · have eq : x = Fn.modulus / 2 := by omega
        rw [Nat.compare_eq_eq.mpr eq] at halfPC
        exact halfPC
    apply finishPlain h throughHalf halfFrame true pc _ pass
    have n : ofBE (key l s).bytes.toList ≠ 0 := zero
    have y : ofBE (key l s).bytes.toList ≤ Fn.modulus / 2 := low
    simp only [traceRoute, if_neg n, if_pos y, List.append_assoc]
  have gt : Fn.modulus / 2 < x := by omega
  rw [Nat.compare_eq_gt.mpr gt] at halfPC
  obtain ⟨d, setupO, orderStart⟩ := comparisonSetup h (c := .order) halfFrame halfPC cBuf (fun _ => cSize)
  obtain ⟨e, orderWalk, orderPC, eBuf, eTab, _, orderFrame⟩ := compareRun h 32 0 rfl orderStart
  have ocmp : compareResult p .order 0 32 = compare x Fn.modulus :=
    (compareResult_value p .order).trans (congrArg (compare x) orderTable_value)
  change e.regs.get? .PC = some (address l.actualEntry
    (Comparison.order.endpoint (compareResult p .order 0 32))) at orderPC
  rw [ocmp] at orderPC
  have both := (throughHalf.append setupO).append orderWalk
  have n : ofBE (key l s).bytes.toList ≠ 0 := zero
  have y : ¬ ofBE (key l s).bytes.toList ≤ Fn.modulus / 2 := low
  by_cases valid : x < Fn.modulus
  · rw [Nat.compare_eq_lt.mpr valid] at orderPC
    obtain ⟨f, setupS, subStart, initMem⟩ := subSetup h orderFrame orderPC eBuf eTab
    obtain ⟨g, sub, subPC, subFrame, bytes, outside⟩ := subtractRun h 31 (by decide) false subStart
    obtain ⟨u, finish, returned, status, mem, frame⟩ := finishRun h true subFrame subPC
    have ok : reference p.bytes = (0, toBE 32 (Fn.modulus - x)) :=
      referenceSubtract _ low valid
    have v : ofBE (key l s).bytes.toList < Fn.modulus := valid
    refine ⟨u, ?_, returned, ?_, ?_, ?_, frame, ?_⟩
    · simpa only [traceRoute, if_neg n, if_neg y, if_pos v, List.append_assoc] using
        (((both.append setupS).append sub).append finish)
    · rw [ok]
      exact status
    · rw [ok, preserveMem (s := s) mem]
      exact subOutput g v bytes
    · intro addr away
      rw [preserveMem (s := s) mem]
      have unchanged := outside addr (fun j hj => h.bufferNoSynonym addr away j hj)
      exact unchanged.trans (congrFun ((preserveMem (s := s) initMem).trans (preserveAll orderFrame)) addr)
    · rw [ok]
      simp
  · have pc : e.regs.get? .PC = some (address l.actualEntry (finishSite false)) := by
      by_cases more : Fn.modulus < x
      · rw [Nat.compare_eq_gt.mpr more] at orderPC
        exact orderPC
      · have eq : x = Fn.modulus := by omega
        rw [Nat.compare_eq_eq.mpr eq] at orderPC
        exact orderPC
    have fail : reference p.bytes = (finishStatus false, p.bytes) :=
      referenceReject _ (.inr (Nat.le_of_not_gt valid))
    have v : ¬ ofBE (key l s).bytes.toList < Fn.modulus := valid
    exact finishPlain h both orderFrame false pc
      (by simp only [traceRoute, if_neg n, if_neg y, if_neg v, List.append_assoc]) fail

private theorem verifiedRun {l s u} (h : Loaded l s) (v : Verified l s u) :
    registered.run l s (traceRoute (key l s)) (s.withRAM u) := by
  refine ⟨⟨u, rfl, v.run, v.returned⟩, ?_⟩
  intro e present same
  have inside := (routeSafe _ h.geometry e present).2.1
  rw [same] at inside
  exact h.geometry.returnOutside inside

private theorem replay {l s t es} (h : Loaded l s) (run : registered.run l s es t) :
    ∃ u, es = traceRoute (key l s) ∧ t = s.withRAM u ∧ Verified l s u := by
  obtain ⟨u, v⟩ := verify h
  obtain ⟨⟨m, same, actual, pc⟩, noReturn⟩ := run
  obtain ⟨trace, machine⟩ := Executes.unique actual v.run pc v.returned noReturn (verifiedRun h v).2
  exact ⟨u, trace, same.trans (congrArg (Guest.withRAM s) machine), v⟩

theorem linux_equal : LinuxExpected := by
  apply completed registered
  · intro l s trace t h run
    obtain ⟨u, _, rfl, v⟩ := replay h run
    change ((u.regs.get? .x10).getD 0) = _
    rw [v.status]
    rfl
  · intro l s trace t h run
    obtain ⟨u, _, rfl, v⟩ := replay h run
    exact ⟨v.bytes, v.outside, v.frame⟩
  · intro l s trace t h run e live
    obtain ⟨u, et, _, v⟩ := replay h run
    rw [et] at live
    exact (routeSafe _ h.geometry e live).2
  · intro l s trace t h run failed
    obtain ⟨u, _, rfl, v⟩ := replay h run
    change (u.regs.get? .x10).getD 0 ≠ 0 at failed
    rw [v.status] at failed
    exact v.rollback failed
  · intro l s trace t h run
    obtain ⟨u, _, rfl, v⟩ := replay h run
    exact ⟨v.returned, v.frame.1⟩
  · constructor
    · intro l s h
      obtain ⟨u, v⟩ := verify h
      exact ⟨_, _, verifiedRun h v⟩
    · intro l s trace t h run
      obtain ⟨u, et, _, _⟩ := replay h run
      rw [et]
      exact routeBound _
  · intro l s trace t l' s' trace' t' h h' same run run'
    obtain ⟨u, et, _, _⟩ := replay h run
    obtain ⟨u', et', _, _⟩ := replay h' run'
    rw [et, et']
    exact congrArg traceRoute same
  · intro l s trace t h run e live
    obtain ⟨u, et, _, _⟩ := replay h run
    rw [et] at live
    exact (routeSafe _ h.geometry e live).1

end Quic.LowS.RISCV64

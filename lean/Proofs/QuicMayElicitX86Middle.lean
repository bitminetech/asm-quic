import Expected.QuicMayElicitX86Middle
import Proofs.QuicMayElicit
import Proofs.QuicMayElicitX86Epilogue

namespace Quic.MayElicit.X86Frame

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def op (i : Nat) : Instr := (middleByteInstructions[i]!).2
private def offs : List Nat := [0, 4, 9, 14, 19, 24, 29, 32, 36, 40, 43, 50, 54, 61, 65, 68, 75, 82, 86, 93, 97, 100, 103, 106, 109]
/-- Normalize the status field at each step to keep kernel reduction linear.
The trace proof shows that this update is the identity at every cutpoint. -/
private def liveState (s : Cpu) : Cpu := { s with ms := none }
private def atStep (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => step (op n) (liveState (atStep s n))

private theorem indexCases (i : Nat) (hi : i < 24) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega

private theorem decodeAt (i : Nat) (hi : i < 24) :
    middleDecode (middleBytes.drop offs[i]!) = some (op i) := by
  rcases indexCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private theorem one (i : Nat) (hi : i < 24) (s : Cpu) (live : s.ms = none) :
    let t := step (op i) s
    t.ms = none ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
      t.rip = s.rip + BitVec.ofNat 64 (offs[i+1]! - offs[i]!) := by
  cases s
  simp only at live
  subst_vars
  rcases indexCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem trace {base : Val} {s : Cpu} (e : MiddleEntry base s) (i : Nat) (hi : i ≤ 24) :
    let t := atStep s i
    t.ms = none ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
      t.rip = base + BitVec.ofNat 64 offs[i]! ∧
      ∀ fuel, middleFetched base s (fuel+i) = middleFetched base t fuel := by
  induction i with
  | zero => exact ⟨e.running, rfl, rfl, by simpa [offs, atStep] using e.ip, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨live, mem, sp, ip, run⟩ := ih (by omega)
    have same : liveState (atStep s i) = atStep s i := by simp [liveState, ← live]
    have next : atStep s (i+1) = step (op i) (atStep s i) := by rw [atStep, same]
    obtain ⟨live', mem', sp', ip'⟩ := one i hi _ live
    have fetch : middleFetch base (atStep s i) = some (op i) := by
      have image : (List.range middleBytes.length).map (fun j =>
          UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j))) = middleBytes := by
        apply List.ext_getElem
        · simp
        · intro j left right
          rw [List.getElem_map, List.getElem_range]
          simpa using congrArg UInt8.ofBitVec (e.image ⟨j, right⟩)
      have small : offs[i]! < 2^64 := by
        rcases indexCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      unfold middleFetch
      rw [mem, image, ip, show ∀ v : Val, base + v - base = v from fun v => by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      exact decodeAt i hi
    dsimp only
    rw [next]
    refine ⟨live', mem'.trans mem, sp'.trans sp, ?_, ?_⟩
    · have le : offs[i]! ≤ offs[i+1]! := by
        rcases indexCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [ip', ip, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le le]
    · intro fuel
      rw [show fuel + i.succ = fuel + 1 + i by omega, run, middleFetched, fetch]
      rfl

private def load64 (s : Cpu) (p k : Val) := s.mem.readSize .q (p + 0 + k)
private def byte (w : Val) := Value.trunc .b w
private def put (old v : Val) := Value.writeView .b old v
private def putFlag (old : Val) (b : Bool) := put old (flagWord b)
private def orByte (x y : Val) := put x (byte (byte x ||| byte y))
private def andByte (x y : Val) := put x (byte (byte x &&& byte y))
private def q (w : Val) := Value.trunc .q w

/-- Preserve high bytes until the final MOVZX, including the upper bits of
the sum whose low byte SETBE overwrites. -/
private def evaluated (s : Cpu) : Val :=
  let conn := load64 s s.regs.rsp 0
  let packet := load64 s s.regs.rsp 8
  let space := load64 s s.regs.rsp 16
  let need := load64 s s.regs.rsp 24
  let a := putFlag s.regs.rax (Flags.subCF .q (load64 s packet 8) 6)
  let b := putFlag s.regs.r9 (Value.isZero .q (Flags.subResult .q (load64 s need 0) 0))
  let refs := orByte a b
  let c := putFlag b (!(Value.isZero .q (q (load64 s packet 0 &&& 2))))
  let d := putFlag s.regs.r10 (!(Value.isZero .q (q (load64 s space 0 &&& 8))))
  let bypass := orByte c d
  let flight := q (load64 s conn 2224)
  let sum := Flags.addResult .q flight 1200
  let noCarry := putFlag s.regs.r11 (!(Flags.addCF .q flight 1200))
  let window := load64 s conn 2232
  let fits := putFlag sum (Flags.subCF .q (q sum) window ||
    Value.isZero .q (Flags.subResult .q (q sum) window))
  Value.trunc .d (byte (byte (andByte refs (orByte bypass (andByte fits noCarry)))))

private theorem evalReg (s : Cpu) : (atStep s 24).regs.rax = evaluated s := by
  rfl

private theorem outputReg (s : Cpu) : (atStep s 24).regs.r8 = saved s 32 := by
  change load64 s s.regs.rsp 32 = _
  simp [load64, saved]

private theorem readPut (x v : Val) : byte (put x v) = byte v := by
  simp [byte, put, Value.writeView, Value.trunc, Size.mask,
    BitVec.and_or_distrib_right, BitVec.and_assoc]

private theorem readByte (x : Val) : byte (byte x) = byte x := by
  simp [byte, Value.trunc, BitVec.and_assoc]

private theorem readFlag (b : Bool) : byte (flagWord b) = flagWord b := by
  cases b <;> decide

private theorem readOr (x y : Val) : byte (orByte x y) = byte x ||| byte y := by
  rw [orByte, readPut, readByte]
  simp [byte, Value.trunc, BitVec.and_or_distrib_right, BitVec.and_assoc]

private theorem readAnd (x y : Val) : byte (andByte x y) = byte x &&& byte y := by
  rw [andByte, readPut, readByte]
  simp [byte, Value.trunc, BitVec.and_assoc]

private theorem extendByte (x : Val) : Value.trunc .d (byte x) = byte x := by
  simp [byte, Value.trunc, Size.mask, BitVec.and_assoc]

private theorem readQ (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes

private theorem combine (a b : Bool) : flagWord a &&& flagWord b = flagWord (b && a) := by
  cases a <;> cases b <;> decide

private theorem belowEqual (a b : Val) : (Flags.subCF .q a b ||
    Value.isZero .q (Flags.subResult .q a b)) = a.ule b := by
  apply Bool.eq_iff_iff.mpr
  have z : a - b = 0 ↔ a = b := by bv_omega
  simp only [Flags.subCF, Value.uval, Value.isZero, Flags.subResult, readQ, BitVec.ule,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, z, ← BitVec.toNat_inj]
  omega

private theorem agreement (s : Cpu) (ring : Val) :
    evaluated s &&& ring = x86Gate (resumeInput s) ring := by
  simp only [evaluated, extendByte, readByte]
  simp only [readAnd, readOr, putFlag, readPut, readFlag,
    combine, belowEqual, q, readQ, Flags.addResult]
  simp [Flags.subCF, Flags.addCF, Value.uval, Size.bits, Value.isZero, Flags.subResult,
    x86Gate, flagsWindow, resumeInput, load64, saved, BitVec.ult, bne]

theorem fetched_middle : MiddleExpected := by
  intro base s e
  obtain ⟨live, mem, sp, ip, run⟩ := trace e 24 (by decide)
  refine ⟨atStep s 24, ?_, live, ip, mem, sp, outputReg s, rfl, ?_⟩
  · exact run 0
  · intro cut
    rw [exitResult, evalReg, mem, sp, agreement]
    exact x86_dataflow _ _ cut

theorem fetched_suffix : SuffixExpected := by
  intro base s e ring
  obtain ⟨u, steps, live, ip, mem, sp, out, kept, result⟩ := fetched_middle base s e.toMiddleEntry
  have target : returnTarget u = returnTarget s := by rw [returnTarget, mem, sp, returnTarget]
  have entry : ExitEntry (base + 109) u :=
    ⟨ip, live, by rw [mem]; exact e.exitImage,
     by rw [out]; exact e.codeSeparate,
     by rw [out, sp]; exact e.returnSeparate,
     by rw [target]; exact e.returnCanonical⟩
  obtain ⟨t, last, done, stack, pc, store, status, tailABI⟩ := fetched_exit _ _ entry
  refine ⟨u, t, steps, last, done, ?_, pc.trans target, ?_, status, tailABI.trans kept⟩
  · rw [stack, sp]
  · rw [store, exitMemory, result ring, mem, out]

end Quic.MayElicit.X86Frame

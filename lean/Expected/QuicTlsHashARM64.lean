import Models.QuicTlsHashARM64

/-! Typed, conditional ARM64 caller specification. This is a development
checkpoint, not a Section 8 verification claim. `run` denotes the linked
`crypto_sha256` execution and `ShaContract` is an explicit assumption about
that pinned external implementation. -/
namespace Quic.TlsHash.ARM64
open Arm64

structure EntryConditions (base delta : BitVec 64) (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.writeReg64 .sp (s.sp - 96)).spAligned = true
  grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true
  readable : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true
  running : s.status = .Running
  pc : s.pc = base
  saveImage : SaveImage base s.mem
  callImage : CallImage base delta s.mem
  restoreImage : RestoreImage base s.mem
  codeSeparate : ∀ i < 68, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j
  layout : TlsLayout (s.writeReg64 .sp (s.sp - 96))
  separate : FrameSeparated base (s.writeReg64 .sp (s.sp - 96))
  transcriptSeparate : ∀ i < 7464, ∀ j < 96,
    s.readReg64 .x0 + 704 + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j

def expectedCall (base delta : BitVec 64) (s : State) : State :=
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .ADD .x1 .x0 616 false) s
  let b := p.evalInst (.addSubImm .W64 .ADD .x0 .x0 704 false) a
  p.evalInst (.bl delta) b

/-- Complete architectural postcondition under development. The caller's
96-byte frame and the crypto callee's 416-byte frame may be changed. -/
def CallerOutcome (base delta : BitVec 64) (run : State → State → Prop) (s : State) : Prop :=
  ∃ t, Steps (program base) s (savePrologue base s) ∧
    Steps (program base) (savePrologue base s) (expectedCall base delta (savePrologue base s)) ∧
    run (expectedCall base delta (savePrologue base s)) t ∧
    Steps (program base) t (restoreFull base t) ∧
    let out := restoreFull base t
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
    (∀ r : Fin 11, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val)))) ∧
    (∀ a, (∀ j < 96, a ≠ s.sp - 96 + BitVec.ofNat 64 j) →
      OutOfWrites (s.writeReg64 .sp (s.sp - 96)) a → out.mem.cells a = s.mem.cells a) ∧
    (∀ i, i < 32 → UInt8.ofNat (out.mem.read8
      (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
      (digest s.mem (s.readReg64 .x0 + 704 + 24)
        (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]!)

def EqualExpected : Prop :=
  ∀ (run : State → State → Prop) (base delta : BitVec 64) (s : State),
    EntryConditions base delta s → ShaContract run (base + 36 + delta) →
    CallerOutcome base delta run s
end Quic.TlsHash.ARM64
